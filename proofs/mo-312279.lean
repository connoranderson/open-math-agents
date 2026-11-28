import OMAStatements.S_mo_312279

namespace OMA.S_mo_312279

open Set

/-- The forward implication only needs strict convexity. -/
private lemma retract_geometry {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [StrictConvexSpace ℝ H] {C : Set H} {r : H → H} (hr : LipschitzWith 1 r)
    (him : ∀ x, r x ∈ C) (hfix : ∀ x ∈ C, r x=x) :
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  have hC : C = {x | r x=x} := Set.ext (fun x => ⟨hfix x,fun h => h ▸ him x⟩)
  refine ⟨⟨r 0,him _⟩,hC ▸ isClosed_eq hr.continuous continuous_id,?_⟩
  intro x hx y hy a b ha hb hab
  let z := AffineMap.lineMap x y b
  have h₁ : dist x (r z) ≤ b*dist x y := by
    have h := hr.dist_le_mul x z
    rw [hfix x hx] at h
    simpa [z,Real.norm_of_nonneg hb] using h
  have h₂ : dist (r z) y ≤ (1-b)*dist x y := by
    have h := hr.dist_le_mul z y
    rw [hfix y hy] at h
    simpa [z,Real.norm_eq_abs,abs_of_nonpos (show b-1 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ 1-b by linarith),neg_sub] using h
  have ht := dist_triangle x (r z) y
  have hz : r z=z := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (by nlinarith) (by nlinarith)
  have hmem := hz ▸ him z
  simpa [z,AffineMap.lineMap_apply_module,show 1-b=a by linarith] using hmem

open scoped RealInnerProductSpace

/-- The variational inequalities at two projected points give the Lipschitz bound. -/
private lemma projection_retraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    ∃ r : H → H, LipschitzWith 1 r ∧ (∀ x, r x ∈ C) ∧ (∀ x ∈ C, r x=x) := by
  classical
  choose r hr hmin using exists_norm_eq_iInf_of_complete_convex hC hclosed.isComplete hconv
  have hvar (x z : H) (hz : z ∈ C) : ⟪x-r x,z-r x⟫ ≤ 0 :=
    ((norm_eq_iInf_iff_real_inner_le_zero hconv (hr x)).mp (hmin x)) z hz
  refine ⟨r,LipschitzWith.of_dist_le_mul (fun x y => ?_),hr,?_⟩
  · have h₁ := hvar x (r y) (hr y)
    have h₂ := hvar y (r x) (hr x)
    let w := r x-r y
    have h₁' : 0 ≤ ⟪x-r x,w⟫ := by
      have e : r y-r x = -w := by simp [w]
      simpa only [e,inner_neg_right,neg_nonpos] using h₁
    change ⟪y-r y,w⟫ ≤ 0 at h₂
    have he : x-y=(x-r x)+w-(y-r y) := by dsimp [w]; abel
    have hsq : ‖w‖^2 ≤ ⟪x-y,w⟫ := by
      rw [he,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq]
      linarith
    have hc := real_inner_le_norm (x-y) w
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    change ‖w‖ ≤ ‖x-y‖
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right
        (by nlinarith : ‖w‖*‖w‖ ≤ ‖x-y‖*‖w‖) ((norm_nonneg w).lt_of_ne (Ne.symm hw))
  · intro x hx
    have h := hvar x x hx
    rw [real_inner_self_eq_norm_sq] at h
    have h0 : ‖x-r x‖=0 := by nlinarith [sq_nonneg ‖x-r x‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

end OMA.S_mo_312279

open OMA.S_mo_312279 in
theorem OMA.solution : type_of% @OMA.S_mo_312279.main := by
  intro H _ _ _ C
  exact ⟨fun ⟨_,hr,him,hfix⟩ => retract_geometry hr him hfix,
    fun ⟨hC,hclosed,hconv⟩ => projection_retraction hC hclosed hconv⟩
