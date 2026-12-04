import RadialSmooth

namespace ExteriorRadial
open Set Filter MeasureTheory OMA.S_mo_117478 ExteriorOrder
open scoped Topology

/-- Exterior radial symmetry is enough. The ambient extension inside the ball is arbitrary. -/
theorem radial_ambient_bound_from_radial_tests {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ}
    (hC : C ∈ radialAdmissibleAt q Set.univ) {u : Space → ℝ} (hu : ContDiff ℝ q u)
    (hc : HasCompactSupport u)
    (radial : ∀ x ∈ exterior, ∀ y ∈ exterior, ‖x‖ = ‖y‖ → u x = u y) :
    (∫ x in exterior, (u x)^4) ≤ C * den (∫ x in exterior, (u x)^2)
      (∫ x in exterior, ‖fderiv ℝ u x‖^2) := by
  let e : Space := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let g : ℝ → ℝ := fun t => u (t • e)
  have hg : ContDiff ℝ q g := hu.comp (contDiff_id.smul contDiff_const)
  have hs : HasCompactSupport g := by
    obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:Space)).mp hc.isBounded
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) B)
    intro t ht
    by_contra hn
    have hm := hB (subset_tsupport u (show t • e ∈ Function.support u from hn))
    exact ht (by simpa [Metric.mem_closedBall, norm_smul, he] using hm)
  have hnorm (x : Space) : ‖‖x‖ • e‖ = ‖x‖ := by simp [norm_smul, he]
  have eq : EqOn u (fun x : Space => g ‖x‖) exterior := by
    intro x hx
    exact radial x hx (‖x‖ • e) (by simpa [exterior,hnorm] using hx) (hnorm x).symm
  have op : IsOpen exterior := isOpen_lt continuous_const continuous_norm
  have h (k : ℕ) : (∫ x in exterior, (u x)^k) = ∫ x in exterior, (g ‖x‖)^k :=
    setIntegral_congr_fun op.measurableSet (fun x hx => congrArg (·^k) (eq hx))
  have heq : (∫ x in exterior, ‖fderiv ℝ u x‖^2) =
      ∫ x in exterior, ‖fderiv ℝ (fun y : Space => g ‖y‖) x‖^2 := by
    apply setIntegral_congr_fun op.measurableSet
    intro x hx
    have hev : u =ᶠ[𝓝 x] (fun y : Space => g ‖y‖) := by
      filter_upwards [op.mem_nhds hx] with y hy using eq hy
    exact congrArg (fun L : Space →L[ℝ] ℝ => ‖L‖^2) hev.fderiv_eq
  rw [h 4,h 2,heq]
  exact radial_bound_from_radial_tests hq hC hg hs

theorem whole_radial_subset_exterior {q : WithTop ℕ∞} (hq : 1 ≤ q) :
    radialAdmissibleAt q Set.univ ⊆ radialAdmissibleAt q exterior :=
  fun _ hC => ⟨hC.1,fun _ hu hc hr => radial_ambient_bound_from_radial_tests hq hC hu hc hr⟩

theorem radial_ambient_bound {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ}
    (hC : C ∈ admissibleAt q Set.univ) {u : Space → ℝ} (hu : ContDiff ℝ q u)
    (hc : HasCompactSupport u)
    (radial : ∀ x ∈ exterior, ∀ y ∈ exterior, ‖x‖ = ‖y‖ → u x = u y) :
    (∫ x in exterior, (u x)^4) ≤ C * den (∫ x in exterior, (u x)^2)
      (∫ x in exterior, ‖fderiv ℝ u x‖^2) :=
  radial_ambient_bound_from_radial_tests hq (admissibleAt_subset_radial _ _ hC) hu hc radial

end ExteriorRadial
#print axioms ExteriorRadial.radial_ambient_bound
#print axioms ExteriorRadial.whole_radial_subset_exterior
