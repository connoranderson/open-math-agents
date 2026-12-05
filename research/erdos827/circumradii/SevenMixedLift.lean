import SevenMixedCover
import Erdos827Bound.Multiple

/-! Each good square pentad lifts independently at every doubled coordinate. -/
open Classical Finset Erdos827 EuclideanGeometry RectangularCircumradii ErdosFiftyNine
namespace SharpHyperbola.Mixed

noncomputable def project (B : Finset Plane) := B.image (fun p => (p 0)^2)

private theorem label_fiber {T Y : Finset ℝ} (nz : ∀t∈T,t≠0) (good : Y∈goodLabels (ConicSigns.squares T)) :
    2^(Y∩cell (ConicSigns.squares T) (tag T) 0).card ≤
      ((distinctFives (T.image point)).filter (fun U => project U=Y)).card := by
  obtain ⟨ys,f,fi,im,win⟩ := mem_filter.mp good
  have sub := (mem_powersetCard.mp ys).1
  have mem (i : Fin 5) : f i∈Y := im ▸ mem_image_of_mem _ (mem_univ i)
  let options (i : Fin 5) := T.filter (fun z => z^2=f i)
  let F := Fintype.piFinset options
  let pick (g : Fin 5 → ℝ) := univ.image (fun i => point (g i))
  have hg {g : Fin 5 → ℝ} (h : g∈F) (i : Fin 5) : g i∈T ∧ (g i)^2=f i :=
    mem_filter.mp ((Fintype.mem_piFinset.mp h) i)
  have det {g k : Fin 5 → ℝ} (gF : g∈F) (kF : k∈F) (i j : Fin 5) (pp : point (g i)=point (k j)) : i=j :=
    fi (((hg gF i).2.symm.trans (congrArg (fun p : Plane => (p 0)^2) pp)).trans (hg kF j).2)
  have inject : Set.InjOn pick (F : Set (Fin 5 → ℝ)) := by
    intro g gF k kF eq
    funext i
    have inK : point (g i)∈pick k := eq ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,pj⟩ := mem_image.mp inK
    obtain rfl := det gF kF i j pj.symm
    exact congrArg (fun p : Plane => p 0) pj.symm
  have lifts : F.image pick ⊆ (distinctFives (T.image point)).filter (fun U => project U=Y) := by
    intro U hu
    obtain ⟨g,gF,rfl⟩ := mem_image.mp hu
    have gi : Function.Injective g := fun i j eq => det gF gF i j (congrArg point eq)
    have pi : Function.Injective (fun i => point (g i)) := fun i j => det gF gF i j
    have G : (fun i => (g i)^2)=f := funext (fun i => (hg gF i).2)
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,squared_parameters_good g (fun i => nz _ (hg gF i).1) gi (G ▸ win)⟩
      · intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact mem_image_of_mem _ (hg gF i).1
      · simp [pick,card_image_of_injective _ pi]
    · simp only [project,pick,image_image]
      change univ.image (fun i => (g i)^2)=Y
      rw [G,im]
  have marked : (univ.filter (fun i : Fin 5 => tag T (f i)=0)).image f =
      Y∩cell (ConicSigns.squares T) (tag T) 0 := by
    ext r
    constructor
    · intro hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact mem_inter.mpr ⟨mem i,mem_filter.mpr ⟨sub (mem i),(mem_filter.mp hi).2⟩⟩
    · intro hr
      obtain ⟨hy,ht⟩ := mem_inter.mp hr
      rw [←im] at hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩,rfl⟩
  have count : F.card = 2^(Y∩cell (ConicSigns.squares T) (tag T) 0).card := by
    have mark := congrArg Finset.card marked
    rw [card_image_of_injective _ fi] at mark
    rw [Fintype.card_piFinset]
    calc
      _ = ∏i : Fin 5, (if tag T (f i)=0 then 2 else 1) :=
        prod_congr rfl (fun i _ => fiber_card nz (sub (mem i)))
      _ = _ := by rw [prod_ite]; simp [mark]
  rw [←count,←card_image_of_injOn inject]
  exact card_le_card lifts

theorem score_lift {T : Finset ℝ} (nz : ∀t∈T,t≠0) : score (goodLabels (ConicSigns.squares T))
    (ConicSigns.squares T) (cell (ConicSigns.squares T) (tag T) 0) ≤ (distinctFives (T.image point)).card := by
  unfold score
  calc
    _ ≤ ∑ Y∈goodLabels (ConicSigns.squares T),
        ((distinctFives (T.image point)).filter (fun U => project U=Y)).card := by
      apply sum_le_sum
      intro Y hY
      rw [if_pos (mem_powersetCard.mp (mem_filter.mp hY).1).1]
      exact label_fiber nz hY
    _ = _ := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := card_le_card (filter_subset _ _)
end SharpHyperbola.Mixed
