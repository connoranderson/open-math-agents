import Erdos827Bound.OfficialExcess
import WedgeShape

/-! The exact relationship between the project deficiency and the number of chord-sharing collisions. -/
open Classical Finset LinkWedges EuclideanGeometry Erdos827 CircumradiusColour RectangularCircumradii
namespace ErdosThirtySeven
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

def orderedAt (c : Finset α → κ) (X P : Finset α) := by
  let V := (X.powersetCard 3).filter (P ⊆ ·)
  exact (V ×ˢ V).filter (fun p => p.2 ≠ p.1 ∧ c p.1=c p.2)

private noncomputable def unordAt (c : Finset α → κ) (X P : Finset α) := by
  classical
  exact (samePairs c X 4).filter (fun p => ∀ T∈p,P⊆T)

private theorem two_members {β : Type*} [DecidableEq β] {p : Finset β} {T U : β}
    (hc : p.card=2) (ht : T∈p) (hu : U∈p) (ne : T≠U) : p={T,U} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset ht (singleton_subset_iff.mpr hu))
  rw [hc,card_pair ne]

private theorem fan_pair_count {c : Finset α → κ} {X P : Finset α} (hp : P∈X.powersetCard 2) :
    (orderedAt c X P).card=2*(unordAt c X P).card := by
  classical
  let A := unordAt c X P
  have eq : orderedAt c X P=A.biUnion (fun p => p.offDiag) := by
    ext ⟨T,U⟩
    constructor
    · intro h
      obtain ⟨ht,hu⟩ := mem_product.mp (mem_filter.mp h).1
      obtain ⟨ht,hpt⟩ := mem_filter.mp ht
      obtain ⟨hu,hpu⟩ := mem_filter.mp hu
      obtain ⟨htx,ht3⟩ := mem_powersetCard.mp ht
      obtain ⟨hux,hu3⟩ := mem_powersetCard.mp hu
      obtain ⟨hne,he⟩ := (mem_filter.mp h).2
      change T.card=3 at ht3
      change U.card=3 at hu3
      change P⊆T at hpt
      change P⊆U at hpu
      change U≠T at hne
      have hi : (T∩U).card≤2 := by
        by_contra! l
        apply hne
        exact (eq_of_subset_of_card_le (inter_subset_right (s₁:=T) (s₂:=U)) (by omega)).symm.trans
          (eq_of_subset_of_card_le inter_subset_left (by omega))
      have hl := card_le_card (subset_inter hpt hpu)
      have h2 := (mem_powersetCard.mp hp).2
      have hun : (T∪U).card=4 := by have := card_union_add_card_inter T U;omega
      have hk : ({T,U}:Finset (Finset α))∈samePairs c X 4 := by
        apply mem_samePairs.mpr
        refine ⟨?_,card_pair hne.symm,?_,by simpa [support] using hun⟩
        · intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl <;> exact ⟨by assumption,by assumption⟩
        · intro u hu v hv
          simp only [mem_insert,mem_singleton] at hu hv
          rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | rfl | exact he | exact he.symm
      exact mem_biUnion.mpr ⟨{T,U},mem_filter.mpr ⟨hk,by
        intro W hw; simp only [mem_insert,mem_singleton] at hw;rcases hw with rfl|rfl <;> assumption⟩,
        mem_offDiag.mpr ⟨by simp,by simp,hne.symm⟩⟩
    · intro h
      obtain ⟨p,hp,ht⟩ := mem_biUnion.mp h
      obtain ⟨hT,hU,ne⟩ := mem_offDiag.mp ht
      obtain ⟨hs,sub⟩ := mem_filter.mp hp
      obtain ⟨htr,_,hm,_⟩ := mem_samePairs.mp hs
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr (htr T hT),sub T hT⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr (htr U hU),sub U hU⟩⟩,ne.symm,hm T hT U hU⟩
  have dis : (↑A : Set (Finset (Finset α))).PairwiseDisjoint (fun p => p.offDiag) := by
    intro p hp q hq ne
    refine disjoint_left.mpr fun z h h' => ?_
    obtain ⟨hp₁,hp₂,hn⟩ := mem_offDiag.mp h
    obtain ⟨hq₁,hq₂,_⟩ := mem_offDiag.mp h'
    exact ne ((two_members (mem_samePairs.mp (mem_filter.mp hp).1).2.1 hp₁ hp₂ hn).trans
      (two_members (mem_samePairs.mp (mem_filter.mp hq).1).2.1 hq₁ hq₂ hn).symm)
  rw [eq,card_biUnion dis,sum_const_nat (m:=2) (fun p hp => by
    rw [offDiag_card,(mem_samePairs.mp (mem_filter.mp hp).1).2.1]),Nat.mul_comm]

private theorem chord_size {c : Finset α → κ} {X P : Finset α} (cap : Erdos827Bound.PairCap c X)
    (hx : X.card=37) (hp : P∈X.powersetCard 2) : (orderedAt c X P).card≤34 := by
  classical
  let V := (X.powersetCard 3).filter (P⊆·)
  have hV : V.card=35 := by
    dsimp [V]
    rw [card_filter_powersetCard_subset _ _ _ (mem_powersetCard.mp hp).1 (by rw [(mem_powersetCard.mp hp).2]; decide),
      (mem_powersetCard.mp hp).2,hx];rfl
  have inj : Set.InjOn Prod.fst (↑(orderedAt c X P) : Set (Finset α × Finset α)) := by
    rintro ⟨T,U⟩ hu ⟨T',W⟩ hw e
    change T=T' at e
    subst T'
    refine Prod.ext (show T=T from rfl) ?_
    by_contra ne
    obtain ⟨hu',nu,cu⟩ := mem_filter.mp hu
    obtain ⟨hw',nw,cw⟩ := mem_filter.mp hw
    obtain ⟨ht,hu⟩ := mem_product.mp hu'
    obtain ⟨_,hw⟩ := mem_product.mp hw'
    have hcap := chord_triangle_cap cap (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hp).2 (c T)
    have sub : ({T,U,W} : Finset (Finset α)) ⊆ (X.powersetCard 3).filter (fun x => P⊆x ∧ c x=c T) := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,rfl⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2,cu.symm⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2,cw.symm⟩
    change U≠W at ne
    change U≠T at nu
    change W≠T at nw
    have h := (card_le_card sub).trans hcap
    simp [nu.symm,nw.symm,ne] at h
  have h := card_le_card_of_injOn Prod.fst (s:=orderedAt c X P) (t:=V)
    (fun v hv => (mem_product.mp (mem_filter.mp hv).1).1) inj
  have even := fan_pair_count (c:=c) hp
  omega

theorem deficiency_identity {X : Finset α} {c : Finset α → κ} (cap : Erdos827Bound.PairCap c X)
    (hx : X.card=37) :
    (∑ P∈X.powersetCard 2, (34-(orderedAt c X P).card)) + 2*(samePairs c X 4).card=22644 := by
  classical
  have split (p) (hp : p∈samePairs c X 4) :
      ((X.powersetCard 2).filter (fun P => ∀ T∈p,P⊆T)).card=1 := by
    obtain ⟨htr,h2,hm,hs⟩ := mem_samePairs.mp hp
    obtain ⟨T,U,ne,rfl⟩ := card_eq_two.mp h2
    have ht := htr T (by simp)
    have hu := htr U (by simp)
    have hun : (T∪U).card=4 := by simpa [support] using hs
    have h := card_union_add_card_inter T U
    have hI : (T∩U).card=2 := by omega
    have eq : ((X.powersetCard 2).filter (fun P => ∀ V∈({T,U} : Finset (Finset α)),P⊆V))={T∩U} := by
      ext P
      simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hp,hh⟩
        exact eq_of_subset_of_card_le (subset_inter (hh T (by simp)) (hh U (by simp)))
          (by rw [hI,(mem_powersetCard.mp hp).2])
      · rintro rfl
        refine ⟨mem_powersetCard.mpr ⟨inter_subset_left.trans ht.1,hI⟩,?_⟩
        intro V hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact inter_subset_left
        · exact inter_subset_right
    rw [eq,card_singleton]
  have H : (∑ P∈X.powersetCard 2,(unordAt c X P).card)=(samePairs c X 4).card := by
    calc _ = ∑ p∈samePairs c X 4, ((X.powersetCard 2).filter (fun P => ∀ T∈p,P⊆T)).card := by
              simp_rw [unordAt,card_eq_sum_ones,sum_filter]
              exact sum_comm
         _ = _ := by rw [sum_const_nat split,Nat.mul_one]
  have hOrdered := sum_congr (s₁:=X.powersetCard 2) (s₂:=X.powersetCard 2) rfl
    (fun P hp => fan_pair_count (c:=c) hp)
  rw [← mul_sum,H] at hOrdered
  rw [← hOrdered,← sum_add_distrib,sum_const_nat (m:=34) (fun P hp => Nat.sub_add_cancel (chord_size cap hx hp)),
    card_powersetCard,hx]
  rfl

noncomputable def deficiency (X : Finset Plane) : ℕ :=
  ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)

theorem deficiency_eq {X : Finset Plane} (gp : InGeneralPosition (X : Set Plane)) (hx : X.card=37) :
    deficiency X + 2*(samePairs rad X 4).card=22644 := by
  have h := deficiency_identity (CircumradiusColour.cap gp) hx
  convert h using 2
  apply sum_congr rfl
  intro P hp
  apply congrArg (34-·)
  apply congrArg Finset.card
  apply filter_congr
  rintro ⟨T,U⟩ htu
  obtain ⟨ht,hu⟩ := mem_product.mp htu
  have hT := mem_powersetCard.mp (mem_filter.mp ht).1
  have hU := mem_powersetCard.mp (mem_filter.mp hu).1
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨r,tr,ur⟩
    exact (rad_agrees gp hT.1 hT.2 tr).trans (rad_agrees gp hU.1 hU.2 ur).symm
  · intro eq
    exact ⟨rad T,on_rad gp hT.1 hT.2,eq ▸ on_rad gp hU.1 hU.2⟩

end ErdosThirtySeven
