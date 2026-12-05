import GeometricSlab
import ShellSum

open Set MeasureTheory OMA.S_mo_117478
namespace ExteriorGeometricSlab

/-- Use only transitions whose inner ball has strictly positive radius.
The remaining innermost mesh bin is approximated by a constant. -/
abbrev Active (r : ℕ → ℝ) (N : ℕ) := {i : Fin N // 0<r (i.val+1)}

theorem shell_budget (r a : ℕ → ℝ) (N : ℕ) (ha : Monotone a) {δ K : ℝ}
    (localCost : ∀ i : Active r N,
      2*Real.pi*δ^2/((r (i.val.val+1))⁻¹ - (r i.val.val)⁻¹) ≤ a (i.val.val+1)-a i.val.val) :
    (∑ i : Active r N, δ^2 *((2*Real.pi)*K^2/((r (i.val.val+1))⁻¹ - (r i.val.val)⁻¹))) ≤ K^2*(a N-a 0) := by
  classical
  let d := fun j : ℕ => a (j+1)-a j
  have monoTerm : ∀ i : Active r N, δ^2 *((2*Real.pi)*K^2/((r (i.val.val+1))⁻¹ - (r i.val.val)⁻¹)) ≤ K^2*d i.val.val := by
    intro i
    apply le_trans _ (mul_le_mul_of_nonneg_left (localCost i) (sq_nonneg K))
    exact le_of_eq (by ring)
  apply (Finset.sum_le_sum (fun i _ => monoTerm i)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    (∑ i : Active r N, d i.val.val) = ∑ i : Fin N with 0<r (i.val+1),d i.val := by
      simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter
        (s:=Finset.univ) (p:=fun i : Fin N => 0<r (i.val+1)) (fun i => d i.val)
    _ ≤ ∑ i : Fin N, d i.val := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun i _ _ => sub_nonneg.mpr (ha (Nat.le_succ i.val)))
    _ = a N-a 0 := (Fin.sum_univ_eq_sum_range d N).trans (Finset.sum_range_sub a N)

theorem finite_approximation {R A : ℝ → ℝ} (hr : Antitone R) (eng : Monotone A)
    {δ K : ℝ} (hδ : 0<δ) (hK : 1<K) (N : ℕ)
    (strict : ∀ j : ℕ, j<N → 0<R (((j+1:ℕ):ℝ)*δ) → R (((j+1:ℕ):ℝ)*δ)<R ((j:ℝ)*δ))
    (iso : ∀ j : ℕ, j<N → 0<R (((j+1:ℕ):ℝ)*δ) →
      ∀ᵐ t ∂volume.restrict (Icc ((j:ℝ)*δ) (((j+1:ℕ):ℝ)*δ)),
      (2*Real.pi*(R t)^2)^2 ≤ deriv A t * (-deriv (ballMass R) t)) :
    let r := fun j : ℕ => R ((j:ℝ)*δ)
    ∃ F : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      (∀ x y : Space, ‖x‖≤‖y‖ → 0≤F y ∧ F y≤F x) ∧
      (∀ x, (∑ i : Active r N, if ‖x‖≤r (i.val.val+1) then δ else 0) ≤ F x ∧
        F x ≤ ∑ i : Active r N, if ‖x‖<r i.val.val then δ else 0) ∧
      (∫ x in half, ‖fderiv ℝ F x‖^2) ≤ K^2*(A ((N:ℝ)*δ)-A 0) := by
  classical
  intro r
  let grid := fun j : ℕ => (j:ℝ)*δ
  have increasing : Monotone grid := fun i j h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hδ.le
  have decreasing : Antitone r := hr.comp_monotone increasing
  have ordering (i j : Active r N) (ne : i≠j) :
      r i.val.val ≤ r (j.val.val+1) ∨ r j.val.val ≤ r (i.val.val+1) := by
    have h : i.val.val ≠ j.val.val := fun e => ne (Subtype.ext (Fin.ext e))
    exact (lt_or_gt_of_ne h).elim (fun ij => Or.inr (decreasing ij)) (fun ji => Or.inl (decreasing ji))
  obtain ⟨F,fs,fc,m,bands,cost⟩ := ExteriorSmoothShell.finite_shells
    (fun i : Active r N => r (i.val.val+1)) (fun i => r i.val.val) (fun _ => δ)
    (fun i => i.property) (fun i => strict _ i.val.isLt i.property) (fun _ => hδ.le) hK ordering
  refine ⟨F,fs,fc,m,bands,cost.trans ?_⟩
  have step : ∀ i : Active r N, 2*Real.pi*δ^2/((r (i.val.val+1))⁻¹-(r i.val.val)⁻¹)
      ≤ A (grid (i.val.val+1))-A (grid i.val.val) := by
    intro i
    have b := condenser_cost hr eng (increasing (Nat.le_succ i.val.val)) i.property
      (strict _ i.val.isLt i.property) (iso _ i.val.isLt i.property)
    have width : grid (i.val.val+1)-grid i.val.val=δ := by simp [grid,add_mul]
    simpa only [width] using b
  simpa [grid] using shell_budget r (A ∘ grid) N (eng.comp increasing) (K:=K) step

end ExteriorGeometricSlab
#print axioms ExteriorGeometricSlab.finite_approximation
