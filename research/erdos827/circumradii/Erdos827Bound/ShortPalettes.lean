import Erdos827Bound.LightCycles
import Erdos827Bound.RepeatedQuartets
/-! Rooted short-cycle candidates that a quartet can supply. -/
open Classical Finset LinkWedges EuclideanGeometry Erdos827 CircumradiusColour RectangularCircumradii FanStability
namespace ErdosThirtySeven
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem large_fiber_unique (K : Finset κ) (S : Finset α) (f : α → κ) (j : ℕ) (small : S.card<2*j) :
    (K.filter (fun k=>j≤(S.filter (fun x=>f x=k)).card)).card≤1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have dx := (mem_filter.mp hx).2
  have dy := (mem_filter.mp hy).2
  let A := S.filter (fun z=>f z=x)
  let B := S.filter (fun z=>f z=y)
  have dis : Disjoint A B := disjoint_left.mpr (fun z ha hb => ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  have sub : A∪B⊆S := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint dis] at h
  change j≤A.card at dx
  change j≤B.card at dy
  omega

noncomputable def triPalette (X Q : Finset Plane) :=
  (radii X).filter (fun r=>3≤((Q.powersetCard 3).filter (fun T=>rad T=r)).card)

noncomputable def quadPalette (X Q : Finset Plane) (a : Plane) :=
  (radii X).filter (fun r=>4≤((Q.powersetCard 2).filter (fun P=>rad (insert a P)=r)).card)

theorem quad_palette_card (X Q : Finset Plane) (q4 : Q.card=4) (a : Plane) : (quadPalette X Q a).card≤1 :=
  large_fiber_unique _ _ _ 4 (by rw [card_powersetCard,q4];decide)

theorem tri_palette_surplus (X Q : Finset Plane) (q4 : Q.card=4) :
    2*(triPalette X Q).card≤(samePairs rad Q 4).card-1 := by
  classical
  have unique : (triPalette X Q).card≤1 :=
    large_fiber_unique _ _ _ 3 (by rw [card_powersetCard,q4];decide)
  by_cases any : (triPalette X Q).Nonempty
  · obtain ⟨r,hr⟩:=any
    let F := (Q.powersetCard 3).filter (fun T=>rad T=r)
    have f3 : 3≤F.card := (mem_filter.mp hr).2
    have sub : F.powersetCard 2⊆samePairs rad Q 4 := by
      intro p hp
      obtain ⟨pf,p2⟩:=mem_powersetCard.mp hp
      obtain ⟨T,U,ne,eq⟩:=card_eq_two.mp p2
      have tF := pf (show T∈p by rw [eq];simp)
      have uF := pf (show U∈p by rw [eq];simp)
      obtain ⟨tq,t3⟩ := mem_powersetCard.mp (mem_filter.mp tF).1
      obtain ⟨uq,u3⟩ := mem_powersetCard.mp (mem_filter.mp uF).1
      have union : (T∪U).card=4 := by
        have up := card_le_card (union_subset tq uq)
        by_contra no
        have l := card_le_card (subset_union_left (s₂:=U) (s₁:=T))
        have a := eq_of_subset_of_card_le (subset_union_left (s₂:=U) (s₁:=T)) (by omega)
        have b := eq_of_subset_of_card_le (subset_union_right (s₂:=U) (s₁:=T)) (by omega)
        exact ne (a.trans b.symm)
      refine mem_samePairs.mpr ⟨fun t ht=>mem_powersetCard.mp (mem_filter.mp (pf ht)).1,p2,
        fun t ht u hu=>(mem_filter.mp (pf ht)).2.trans (mem_filter.mp (pf hu)).2.symm,?_⟩
      simpa [eq,support] using union
    have many := card_le_card sub
    rw [card_powersetCard] at many
    have three := Nat.choose_le_choose 2 f3
    change 3≤F.card.choose 2 at three
    omega
  · simp [not_nonempty_iff_eq_empty.mp any]

end ErdosThirtySeven
