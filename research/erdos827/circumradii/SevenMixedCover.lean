import SevenMixedQuartets

/-! The seven- and eight-magnitude theorems certify every eligible pool. -/
open Classical Finset Erdos827 EuclideanGeometry RectangularCircumradii
namespace SharpHyperbola.Mixed

noncomputable def goodLabels (W : Finset ℝ) : Finset (Finset ℝ) :=
  (W.powersetCard 5).filter (fun Y => ∃ f : Fin 5 → ℝ, Function.Injective f ∧
    univ.image f=Y ∧ FiveGood f)

theorem labels_five {Y W : Finset ℝ} (h : Y∈goodLabels W) : Y.card=5 :=
  (mem_powersetCard.mp (mem_filter.mp h).1).2

private theorem witness {W A : Finset ℝ} (sub : A⊆W) {k : ℕ} {x : Fin k → ℝ}
    (mem : ∀i,x i∈A) (xi : Function.Injective x)
    (winner : ∃ f : Fin 5 → Fin k,Function.Injective f ∧ FiveGood (x ∘ f)) :
    ∃ Y∈goodLabels W,Y⊆A := by
  obtain ⟨f,fi,win⟩ := winner
  let y := x ∘ f
  have inj : Function.Injective y := xi.comp fi
  have inc : univ.image y⊆A := by
    intro z h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem _
  refine ⟨_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc.trans sub,?_⟩,y,inj,rfl,win⟩,inc⟩
  rw [card_image_of_injective _ inj]
  simp

theorem geometric_cover (seven : Signed.MagnitudeBound 7) {T : Finset ℝ} (nz : ∀ t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) :
    Cover (goodLabels (ConicSigns.squares T)) (ConicSigns.squares T) (tag T) := by
  intro A sub ha
  rcases ha with eight|⟨sev,safe⟩
  · let x := A.orderEmbOfFin eight
    have xa (i : Fin 8) := A.orderEmbOfFin_mem eight i
    have pre (i : Fin 8) : ∃t∈T,t^2=x i := mem_image.mp (sub (xa i))
    choose t ht sq using pre
    have positive (i : Fin 8) : 0<x i := sq i ▸ sq_pos_of_ne_zero (nz _ (ht i))
    have diff {i j : Fin 8} (ne : i≠j) : (t i)^2≠(t j)^2 := by
      rw [sq,sq];exact x.injective.ne ne
    apply witness sub xa x.injective
    apply Signed.GPEight.magnitude_eight_gp x t positive x.strictMono
    intro a b c d ab bc cd eq
    apply (tag_single nz gp (ht a) (ht b) (ht c) (ht d) (diff ab.ne) (diff (ab.trans bc).ne)
      (diff ((ab.trans bc).trans cd).ne) (diff bc.ne) (diff (bc.trans cd).ne) (diff cd.ne) _).1
    simpa only [sq] using eq
  · let x := A.orderEmbOfFin sev
    have xa (i : Fin 7) := A.orderEmbOfFin_mem sev i
    have pre (i : Fin 7) : ∃t∈T,t^2=x i := mem_image.mp (sub (xa i))
    choose t ht sq using pre
    have positive (i : Fin 7) : 0<x i := sq i ▸ sq_pos_of_ne_zero (nz _ (ht i))
    have diff {i j : Fin 7} (ne : i≠j) : (t i)^2≠(t j)^2 := by
      rw [sq,sq];exact x.injective.ne ne
    have ma (i : Fin 7) : (t i)^2∈A := sq i ▸ xa i
    apply witness sub xa x.injective
    apply seven x positive x.strictMono
    intro a b c d ab ac ad bc bd cd eq
    exact safe_excludes_unit nz gp safe (ht a) (ht b) (ht c) (ht d) (ma a) (ma b) (ma c) (ma d)
      (diff ab) (diff ac) (diff ad) (diff bc) (diff bd) (diff cd) (by simpa only [sq] using eq)
end SharpHyperbola.Mixed
