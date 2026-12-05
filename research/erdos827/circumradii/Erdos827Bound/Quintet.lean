import WedgeRooted

open Finset
namespace LinkWedges
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem quintet_data {c : Finset α → κ} {Y : Finset α}
    (cap : ∀ P ⊆ Y, P.card=2 → ∀ r, ((Y \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    {T : Finset α} {p : Finset (Finset α)}
    (hw : (T,p) ∈ flags c Y) (hs : (support p).card = 5) :
    p ∈ covered c Y ∧ ∃ a ∈ Y, (T,p) ∈ rooted c Y a ∧
      ∀ b, (∀ U ∈ p,b ∈ U) → b=a := by
  classical
  obtain ⟨hT,h2,hn⟩ := mem_flags.mp hw
  obtain ⟨U,V,ne,rfl⟩ := card_eq_two.mp h2
  have hu : U∈neighbors c Y T := hn (by simp)
  have hv : V∈neighbors c Y T := hn (by simp)
  obtain ⟨Tinc,hcore,_⟩ := wedge_shape cap hu hv ne
  obtain ⟨_,huy,_,hu3,_,huc⟩ := neighbor_data hu
  obtain ⟨_,hvy,_,hv3,_,hvc⟩ := neighbor_data hv
  have hr : (U∩V).card=1 := by
    rw [support_pair] at hs
    have h := card_union_add_card_inter U V
    omega
  obtain ⟨a,ea⟩ := card_eq_one.mp hcore
  have ha : a ∈ (T∩U)∩(T∩V) := ea ▸ mem_singleton_self _
  obtain ⟨⟨haT,haU⟩,_,haV⟩ := mem_inter.mp ha |>.imp mem_inter.mp mem_inter.mp
  have haI : a ∈ U∩V := mem_inter.mpr ⟨haU,haV⟩
  have single : U∩V={a} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr haI)
    simpa using hr.le
  constructor
  · apply mem_filter.mpr
    constructor
    · apply mem_samePairs.mpr
      refine ⟨?_,card_pair ne,?_,hs⟩
      · intro S hS
        simp only [mem_insert,mem_singleton] at hS
        rcases hS with rfl|rfl
        · exact ⟨huy,hu3⟩
        · exact ⟨hvy,hv3⟩
      · intro S hS W hW
        simp only [mem_insert,mem_singleton] at hS hW
        rcases hS with rfl|rfl <;> rcases hW with rfl|rfl <;> first | rfl | exact huc.trans hvc.symm | exact hvc.trans huc.symm
    · exact ⟨support {T,U},mem_image.mpr ⟨{T,U},(mem_neighbors.mp hu).2.2,rfl⟩,
        by simpa only [support_pair] using union_subset Tinc (subset_union_left (s₁:=U) (s₂:=V))⟩
  · refine ⟨a,huy haU,mem_filter.mpr ⟨hw,hs,haT,?_⟩,?_⟩
    · intro S hS
      simp only [mem_insert,mem_singleton] at hS
      rcases hS with rfl|rfl <;> assumption
    · intro b hb
      have hi : b∈U∩V := mem_inter.mpr ⟨hb U (by simp),hb V (by simp)⟩
      simpa [single] using hi

/-- Summing the rooted four-vertex link bound counts each pair of ends at a unique vertex. -/
theorem quintet_local_of_rooted {c : Finset α → κ} {Y : Finset α}
    (cap : ∀ P ⊆ Y, P.card=2 → ∀ r, ((Y \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    [∀ a, Decidable (cycleApex c (Y.erase a) a)]
    (root_bound : ∀ a∈Y, (rooted c Y a).card ≤ ((rooted c Y a).image Prod.snd).card +
      2 * (if cycleApex c (Y.erase a) a then 1 else 0)) :
    ((flags c Y).filter (fun w => (support w.2).card=5)).card ≤ (covered c Y).card +
      2*(Y.filter (fun a => cycleApex c (Y.erase a) a)).card := by
  classical
  let R := rooted c Y
  let I := fun a => (R a).image Prod.snd
  have allF : (flags c Y).filter (fun w => (support w.2).card=5) ⊆ Y.biUnion R := by
    intro ⟨T,p⟩ h
    obtain ⟨hw,hs⟩ := mem_filter.mp h
    obtain ⟨_,a,ha,har,_⟩ := quintet_data cap hw hs
    exact mem_biUnion.mpr ⟨a,ha,har⟩
  have dis : (↑Y : Set α).PairwiseDisjoint I := by
    intro a ha b hb nab
    refine disjoint_left.mpr fun p hpa hpb => ?_
    obtain ⟨⟨T,p'⟩,ht,eq⟩ := mem_image.mp hpa
    change p'=p at eq
    subst p'
    obtain ⟨hw,hs,_,hcommon⟩ := mem_filter.mp ht
    obtain ⟨_,z,_,_,uniq⟩ := quintet_data cap hw hs
    obtain ⟨⟨T',p'⟩,ht',eq⟩ := mem_image.mp hpb
    change p'=p at eq
    subst p'
    exact nab ((uniq a hcommon).trans (uniq b (mem_filter.mp ht').2.2.2).symm)
  have sub : Y.biUnion I ⊆ covered c Y := by
    intro p hp
    obtain ⟨a,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨⟨T,p'⟩,ht,eq⟩ := mem_image.mp hi
    change p'=p at eq
    subst p'
    obtain ⟨hw,hs,_⟩ := mem_filter.mp ht
    exact (quintet_data cap hw hs).1
  have hi : (∑ a∈Y,(I a).card) ≤ (covered c Y).card :=
    (card_biUnion dis) ▸ card_le_card sub
  calc _ ≤ (Y.biUnion R).card := card_le_card allF
       _ ≤ ∑ a∈Y,(R a).card := card_biUnion_le
       _ ≤ ∑ a∈Y,((I a).card + 2*(if cycleApex c (Y.erase a) a then 1 else 0)) :=
         sum_le_sum root_bound
       _ = (∑ a∈Y,(I a).card) + 2*(Y.filter (fun a => cycleApex c (Y.erase a) a)).card := by
         rw [sum_add_distrib,← mul_sum,sum_boole]
         rfl
       _ ≤ _ := Nat.add_le_add_right hi _

end LinkWedges
