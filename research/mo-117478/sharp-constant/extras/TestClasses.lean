import Mathlib

open Set Filter
open scoped Topology
abbrev ExteriorSpace := EuclideanSpace ℝ (Fin 3)

theorem analytic_compact_test_vanishes (u : ExteriorSpace → ℝ)
    (hu : ContDiff ℝ ⊤ u) (hc : HasCompactSupport u) : u=0 := by
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem _).mp hc.ne_univ
  have near : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  exact hu.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const near

theorem nonzero_smooth_compact_test :
    ∃ u : ExteriorSpace → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ u 0 = 1 := by
  let b : ContDiffBump (0 : ExteriorSpace) := ⟨1,2,by norm_num,by norm_num⟩
  exact ⟨b,b.contDiff,b.hasCompactSupport,b.one_of_mem_closedBall (by simp [b])⟩

#print axioms analytic_compact_test_vanishes
#print axioms nonzero_smooth_compact_test
