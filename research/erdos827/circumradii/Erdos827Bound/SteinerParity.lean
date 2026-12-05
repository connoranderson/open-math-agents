import Erdos827Bound.SteinerFan
/-! Excluding one or two exceptional vertices via divisibility and vertex degree parity. -/
open Finset LinkWedges
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem chord_sum {X : Finset α} (c : Finset α → κ) (r : κ) :
    (∑P∈X.powersetCard 2,(edgesOn c X P r).card)=3*((X.powersetCard 3).filter (fun T => c T=r)).card := by
  classical
  let T := (X.powersetCard 3).filter (fun T => c T=r)
  have e (P : Finset α) : edgesOn c X P r = T.filter (P⊆·) := by ext t;simp [T,edgesOn,and_assoc,and_left_comm,and_comm]
  simp_rw [e]
  have swap : (∑P∈X.powersetCard 2,(T.filter (P⊆·)).card)=∑t∈T,((X.powersetCard 2).filter (·⊆t)).card := by
    simp_rw [card_eq_sum_ones,sum_filter];exact sum_comm
  rw [swap]
  have three (t : Finset α) (ht : t∈T) : ((X.powersetCard 2).filter (·⊆t)).card=3 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    have e : (X.powersetCard 2).filter (·⊆t)=t.powersetCard 2 := by
      ext P;simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩
    rw [e,card_powersetCard,sz];rfl
  rw [sum_const_nat three,Nat.mul_comm]

private theorem vertex_sum {X : Finset α} (c : Finset α → κ) (r : κ) (a : α) :
    (∑z∈X.erase a,(edgesOn c X {a,z} r).card)=2*(star c X a r).card := by
  classical
  let G := star c X a r
  have e (z : α) : edgesOn c X {a,z} r=G.filter (z∈·) := by
    ext T;simp [G,star,edgesOn,insert_subset_iff,and_left_comm,and_assoc,and_comm]
  simp_rw [e]
  have swap : (∑z∈X.erase a,(G.filter (z∈·)).card)=∑T∈G,((X.erase a).filter (·∈T)).card := by
    simp_rw [card_eq_sum_ones,sum_filter];exact sum_comm
  rw [swap]
  have two (T : Finset α) (ht : T∈G) : ((X.erase a).filter (·∈T)).card=2 := by
    obtain ⟨tr,atT,_⟩ := mem_filter.mp ht
    obtain ⟨tx,t3⟩ := mem_powersetCard.mp tr
    have e : (X.erase a).filter (·∈T)=T.erase a := by
      ext z;simp only [mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,tx h.2⟩,h.2⟩⟩
    rw [e,card_erase_of_mem atT,t3]
  rw [sum_const_nat two,Nat.mul_comm]

private theorem impossible_almost_steiner {X B : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) (bX : B⊆X) (b2 : B.card=2) (r : κ)
    (others : ∀P∈X.powersetCard 2,P≠B → (edgesOn c X P r).card=1) : False := by
  classical
  let V := X.powersetCard 2
  have memB : B∈V := mem_powersetCard.mpr ⟨bX,b2⟩
  have vc : V.card=1711 := by dsimp [V];rw [card_powersetCard,sz];rfl
  have vrest : (V.erase B).card=1710 := by rw [card_erase_of_mem memB,vc]
  let q := fun P => (edgesOn c X P r).card
  have tot := chord_sum (X:=X) c r
  change (∑P∈V,q P)=_ at tot
  rw [← sum_erase_add _ _ memB,sum_const_nat (fun P hp => others P (mem_erase.mp hp).2 (mem_erase.mp hp).1),vrest] at tot
  have le : q B ≤ 2 := edge_cap cap bX b2 r
  have zero : q B=0 := by omega
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp b2
  have ha : a∈X := bX (eq ▸ mem_insert_self ..)
  have hb : b∈X := bX (eq ▸ Finset.mem_insert_of_mem (mem_singleton_self b))
  have bv : b∈X.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have vrest : ((X.erase a).erase b).card=57 := by rw [card_erase_of_mem bv,card_erase_of_mem ha,sz]
  have one (z : α) (hz : z∈(X.erase a).erase b) : q {a,z}=1 := by
    obtain ⟨zb,hz'⟩ := mem_erase.mp hz
    obtain ⟨za,zX⟩ := mem_erase.mp hz'
    apply others _ (mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr zX),card_pair za.symm⟩)
    intro e
    have zm : z∈B := e ▸ Finset.mem_insert_of_mem (mem_singleton_self z)
    simp [eq,za,zb] at zm
  have loc := vertex_sum (X:=X) c r a
  change (∑z∈X.erase a,q {a,z})=_ at loc
  rw [← sum_erase_add _ _ bv,sum_const_nat one,vrest,← eq,zero] at loc
  omega

/-- At least three links lose at least 28 monochromatic triangle pairs apiece. -/
theorem three_defective {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) : 3 ≤ (X.filter (fun a => fanSum c X a ≤ 46662)).card := by
  classical
  let D := X.filter (fun a => fanSum c X a ≤ 46662)
  change 3 ≤ D.card
  by_contra! few
  obtain ⟨B,badB,bX,b2⟩ := exists_subsuperset_card_eq (s:=D) (t:=X) (filter_subset _ _) (by omega : D.card ≤ 2)
    (by omega : 2 ≤ X.card)
  have normal {a : α} (ha : a∈X) (ab : a∉B) : 46663 ≤ fanSum c X a := by
    by_contra! low
    exact ab (badB (mem_filter.mpr ⟨ha,by omega⟩))
  have large : (X\B).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset bX,sz,b2];decide)
  obtain ⟨a0,h0⟩ := large
  obtain ⟨a0X,a0B⟩ := mem_sdiff.mp h0
  obtain ⟨r,hr,ref⟩ := unique_partial_chord cap sz a0X (normal a0X a0B)
  have common {a b : α} (ha : a∈X) (aB : a∉B) (hb : b∈X) (ba : b≠a) :
      (edgesOn c X {a,b} r).card=1 := by
    by_cases e : a=a0
    · subst a;exact (ref b hb ba).1
    obtain ⟨s,hs,other⟩ := unique_partial_chord cap sz ha (normal ha aB)
    have same : s=r := by
      by_contra different
      have neq := (ref a ha e).2 s hs different
      have eq := (other a0 a0X (Ne.symm e)).1
      exact neq (by rwa [Finset.pair_comm a a0] at eq)
    exact same ▸ (other b hb ba).1
  apply impossible_almost_steiner cap sz bX b2 r
  intro P hP PB
  obtain ⟨pX,p2⟩ := mem_powersetCard.mp hP
  have existsGood : ∃a∈P,a∉B := by
    by_contra! all
    exact PB (eq_of_subset_of_card_le all (by omega))
  obtain ⟨a,ap,aB⟩ := existsGood
  have pc : (P.erase a).card=1 := by rw [card_erase_of_mem ap,p2]
  obtain ⟨b,be⟩ := card_eq_one.mp pc
  have bP : b∈P.erase a := be ▸ mem_singleton_self b
  have e : P={a,b} := by rw [← be,insert_erase ap]
  rw [e]
  exact common (pX ap) aB (pX (mem_erase.mp bP).2) (mem_erase.mp bP).1

end FanStability
