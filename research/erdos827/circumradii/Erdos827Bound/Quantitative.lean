import Erdos827Bound.Count59
import Erdos827Bound.Sixty

open Finset LinkWedges
namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

noncomputable def rainbowFives (c : Finset α → κ) (X : Finset α) := by
  classical
  exact (X.powersetCard 5).filter (fun Y => ∀ T⊆Y, ∀ U⊆Y, #T=3 → #U=3 → c T=c U → T=U)

/-- Count all five-sets having a failure of injectivity of triangle colors. -/
theorem count_bad_fives (c : Finset α → κ) (X : Finset α) :
    #(X.powersetCard 5) + #(covered c X) ≤ #(rainbowFives c X) +
      #(upperShadow X (poor4 c X)) + #(samePairs c X 5) := by
  classical
  let S := upperShadow X (poor4 c X)
  let P := samePairs c X 5
  let C := covered c X
  have hCP : C ⊆ P := filter_subset _ _
  let good := rainbowFives c X
  let bad := X.powersetCard 5 \ good
  have collect : bad ⊆ S ∪ (P \ C).image support := by
    intro Y hbad
    obtain ⟨hY,hnot⟩ := mem_sdiff.mp hbad
    by_cases hs : Y ∈ S
    · exact mem_union_left _ hs
    · obtain ⟨hy,hy5⟩ := mem_powersetCard.mp hY
      have wrong : ¬(∀ T⊆Y, ∀ U⊆Y, #T=3 → #U=3 → c T=c U → T=U) :=
        fun h => hnot (mem_filter.mpr ⟨hY,h⟩)
      push Not at wrong
      obtain ⟨T,ht,U,hu,ht3,hu3,hc,ne⟩ := wrong
      let p : Finset (Finset α) := {T,U}
      have constr (k : ℕ) (h : #(T ∪ U) = k) : p ∈ samePairs c X k := by
        refine mem_samePairs.mpr ⟨?_,card_pair ne,?_,?_⟩
        · intro A ha
          rcases (by simpa [p] using ha : A = T ∨ A = U) with rfl|rfl
          · exact ⟨ht.trans hy,ht3⟩
          · exact ⟨hu.trans hy,hu3⟩
        · intro A ha B hb
          simp only [p,mem_insert,mem_singleton] at ha hb
          rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
        · simpa [p,support] using h
      have hun : T ∪ U ⊆ Y := union_subset ht hu
      have hle := card_le_card hun
      have hlt : 3 < #(T ∪ U) := by
        by_contra! h
        have e₁ : T = T ∪ U := eq_of_subset_of_card_le subset_union_left (by omega)
        have e₂ : U = T ∪ U := eq_of_subset_of_card_le subset_union_right (by omega)
        exact ne (e₁.trans e₂.symm)
      have hfour : #(T ∪ U) ≠ 4 := by
        intro h
        apply hs
        apply mem_filter.mpr
        exact ⟨hY,support p,mem_image.mpr ⟨p,constr 4 h,rfl⟩,by simpa [p,support] using hun⟩
      have heq : support p = Y := by
        simpa [p,support] using eq_of_subset_of_card_le hun (by omega)
      refine mem_union_right _ (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨constr 5 (by omega),?_⟩,heq⟩)
      intro hc
      apply hs
      exact mem_filter.mpr ⟨hY,heq ▸ (mem_filter.mp hc).2⟩
  have h := (card_le_card collect).trans (card_union_le _ _)
  have him := card_image_le (s := P \ C) (f := support)
  have hd := card_sdiff_add_card_eq_card hCP
  have partition : #bad + #good = #(X.powersetCard 5) :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  change #(X.powersetCard 5)+#C ≤ #good+#S+#P
  omega

/-- The 60-point argument guarantees at least 20532 actual rainbow five-subsets. -/
theorem many_rainbows60 {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=60)
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      212*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    20532 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow60 hn (poor4_subset (c:=c))
  have ed := edge_pairs60 cap hn
  have fa := common_vertex_budget60 cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=34220 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5461512 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega

/-- The 59-point argument guarantees at least 284 actual rainbow five-subsets. -/
theorem many_rainbows59 {X : Finset α} {c : Finset α → κ} (cap : PairCap c X) (hn : #X=59)
    (crossing : 108*shadowN6 X (poor4 c X) ≤ 29*shadowDelta X (poor4 c X))
    (wedge : 20*#(samePairs c X 4) ≤ 5*#(covered c X)+
      212*(#(samePairs c X 4)-#(poor4 c X))+15*#(X.powersetCard 3)) :
    284 ≤ #(rainbowFives c X) := by
  have cover := count_bad_fives c X
  have sh := shadow59_strengthened hn (poor4_subset (c:=c)) crossing
  have ed := edge_sharp59 cap hn
  have fa := fan_sharp59 cap hn
  have hD : #(poor4 c X) ≤ #(samePairs c X 4) := card_image_le
  have h3 : #(X.powersetCard 3)=32509 := by rw [card_powersetCard,hn];rfl
  have h5 : #(X.powersetCard 5)=5006386 := by rw [card_powersetCard,hn];rfl
  rw [h3] at sh wedge
  rw [h5] at cover
  omega

end Erdos827Bound
