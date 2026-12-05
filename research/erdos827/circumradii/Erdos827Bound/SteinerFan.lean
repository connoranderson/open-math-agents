import Erdos827Bound.FanStability
/-! Necessary chord incidence constraints for a near-maximal 59-point fan. -/
open Finset LinkWedges
namespace FanStability
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

def colors (c : Finset α → κ) (X : Finset α) := (X.powersetCard 3).image c

def star (c : Finset α → κ) (X : Finset α) (a : α) (k : κ) :=
  (X.powersetCard 3).filter (fun T => a∈T ∧ c T=k)

def edgesOn (c : Finset α → κ) (X P : Finset α) (k : κ) :=
  (X.powersetCard 3).filter (fun T => P⊆T ∧ c T=k)

def fanSum (c : Finset α → κ) (X : Finset α) (a : α) :=
  ∑k∈colors c X,((star c X a k).card).choose 2

private theorem swap_count {β γ : Type*} (s : Finset β) (t : Finset γ)
    (p : β → γ → Prop) [DecidableRel p] :
    (∑x∈s,(t.filter (fun y => p x y)).card) = ∑y∈t,(s.filter (fun x => p x y)).card := by
  simp_rw [card_eq_sum_ones,sum_filter]
  exact sum_comm

theorem star_mass {X : Finset α} (c : Finset α → κ) {a : α} (ha : a∈X) :
    (∑k∈colors c X,(star c X a k).card) = (X.card-1).choose 2 := by
  classical
  let G := (X.powersetCard 3).filter (a∈·)
  have eq (k : κ) : star c X a k=G.filter (fun T => c T=k) := by ext T;simp [star,G,and_assoc]
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter]
  have im : G.filter (fun T => c T∈colors c X)=G := by
    apply filter_true_of_mem
    exact fun _ ht => mem_image_of_mem _ (mem_filter.mp ht).1
  have e : G=(X.powersetCard 3).filter ({a}⊆·) := by ext T;simp [G]
  rw [im,e,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),card_singleton]

theorem fanSum_le {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) {a : α} (ha : a∈X) : fanSum c X a ≤ 46690 := by
  refine Erdos827Bound.tight_apex _ _ (fun k _ => ?_) ?_
  · have h := Erdos827Bound.fan_count_le cap ha k
    rwa [sz] at h
  · rw [star_mass c ha,sz]
    decide

theorem edge_cap {X P : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (pX : P⊆X) (p2 : P.card=2) (k : κ) : (edgesOn c X P k).card ≤ 2 := by
  classical
  let E := (X\P).filter (fun z => c (insert z P)=k)
  have sub : edgesOn c X P k ⊆ E.image (fun z => insert z P) := by
    intro T ht
    obtain ⟨hT,pT,hk⟩ := mem_filter.mp ht
    obtain ⟨tx,t3⟩ := mem_powersetCard.mp hT
    have size : (T\P).card=1 := by rw [card_sdiff_of_subset pT,t3,p2]
    obtain ⟨z,ze⟩ := card_eq_one.mp size
    have hz : z∈T\P := ze ▸ mem_singleton_self z
    have ident : insert z P=T := by rw [insert_eq,← ze,sdiff_union_of_subset pT]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨tx (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩,
      ident ▸ hk⟩,ident⟩
  exact (card_le_card sub).trans (card_image_le.trans (cap P pX p2 k))

theorem edge_total {X P : Finset α} (c : Finset α → κ) (sz : X.card=59) (sub : P⊆X) (p2 : P.card=2) :
    (∑k∈colors c X,(edgesOn c X P k).card)=57 := by
  classical
  let G := (X.powersetCard 3).filter (P⊆·)
  have e (k : κ) : edgesOn c X P k=G.filter (fun T => c T=k) := by ext T;simp [edgesOn,G,and_assoc]
  simp_rw [e]
  rw [sum_card_fiberwise_eq_card_filter]
  have im : G.filter (fun T => c T∈colors c X)=G := by
    apply filter_true_of_mem
    exact fun _ ht => mem_image_of_mem _ (mem_filter.mp ht).1
  rw [im,card_filter_powersetCard_subset P X 3 sub (by omega),p2,sz]
  rfl

theorem stars_touch_twice {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) {a b : α} (ha : a∈X) (hb : b∈X) (ne : b≠a) (k : κ)
    (full : (star c X a k).card=58) : (edgesOn c X {a,b} k).card=2 := by
  classical
  let V := X.erase a
  let G := star c X a k
  let f (z : α) := (G.filter (z∈·)).card
  have ed (z : α) : G.filter (z∈·)=edgesOn c X {a,z} k := by
    ext T
    simp [G,star,edgesOn,insert_subset_iff,and_left_comm,and_assoc,and_comm]
  have val (z : α) (hz : z∈V) : f z ≤ 2 := by
    obtain ⟨n,h⟩ := mem_erase.mp hz
    change (G.filter (z∈·)).card ≤ 2
    rw [ed]
    exact edge_cap cap (insert_subset ha (singleton_subset_iff.mpr h)) (card_pair n.symm) k
  have vsize : V.card=58 := by dsimp [V];rw [card_erase_of_mem ha,sz]
  have tot : (∑z∈V,f z)=116 := by
    change (∑z∈V,(G.filter (z∈·)).card)=116
    rw [swap_count V G (fun z T => z∈T)]
    have two (T : Finset α) (ht : T∈G) : (V.filter (·∈T)).card=2 := by
      obtain ⟨tr,atT,_⟩ := mem_filter.mp ht
      obtain ⟨tx,t3⟩ := mem_powersetCard.mp tr
      have e : V.filter (·∈T)=T.erase a := by
        ext z
        simp only [V,mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,tx h.2⟩,h.2⟩⟩
      rw [e,card_erase_of_mem atT,t3]
    rw [sum_const_nat two]
    change (star c X a k).card*2=116
    omega
  have bv : b∈V := mem_erase.mpr ⟨ne,hb⟩
  have lim := sum_le_sum (s:=V.erase b) (fun z hz => val z (mem_erase.mp hz).2)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem bv,vsize] at lim
  have s := sum_erase_add V f bv
  have m := val b bv
  have target : f b=2 := by omega
  change (G.filter (b∈·)).card=2 at target
  rwa [ed] at target

theorem unique_partial_chord {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=59) {a : α} (ha : a∈X) (close : 46663 ≤ fanSum c X a) :
    ∃r∈colors c X, ∀b∈X,b≠a → (edgesOn c X {a,b} r).card=1 ∧
      ∀s∈colors c X,s≠r → (edgesOn c X {a,b} s).card≠1 := by
  classical
  let K := colors c X
  have mass := star_mass c ha
  rw [sz] at mass
  obtain ⟨r,hr,_,all⟩ := local_rigidity K (fun k => (star c X a k).card)
    (fun k _ => by have h := Erdos827Bound.fan_count_le cap ha k;rwa [sz] at h) mass close
  refine ⟨r,hr,?_⟩
  intro b hb ne
  let P : Finset α := {a,b}
  let q (s : κ) := (edgesOn c X P s).card
  have ps : P⊆X := insert_subset ha (singleton_subset_iff.mpr hb)
  have p2 : P.card=2 := card_pair ne.symm
  have other (s : κ) (hs : s∈K) (ns : s≠r) : q s=0 ∨ q s=2 := by
    rcases all s hs ns with h|h
    · left
      have sub : edgesOn c X P s ⊆ star c X a s := by
        intro T ht
        obtain ⟨tri,pt,col⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨tri,pt (mem_insert_self ..),col⟩
      have t := card_le_card sub
      change q s ≤ _ at t
      omega
    · right
      exact stars_touch_twice cap sz ha hb ne s h
  have even : (∑s∈K.erase r,q s)=2*(∑s∈K.erase r,q s/2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    rcases other s (mem_erase.mp hs).2 (mem_erase.mp hs).1 with h|h <;> rw [h] <;> decide
  have tot := edge_total c sz ps p2
  change (∑s∈K,q s)=57 at tot
  have sm := sum_erase_add K q hr
  have upper : q r ≤ 2 := edge_cap cap ps p2 r
  refine ⟨show q r=1 by omega,fun s hs ns => ?_⟩
  change q s≠1
  rcases other s hs ns with h|h <;> omega

end FanStability
