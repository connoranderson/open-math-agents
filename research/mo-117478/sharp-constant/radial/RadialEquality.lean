import RadialAmbient
import RadialDilation
import WholeSpaceOrder

/-! The radial whole-space and exterior problems have the same set of admissible constants. -/
namespace ExteriorRadial
open Set MeasureTheory OMA.S_mo_117478 ExteriorOrder

theorem radial_constants_eq {q : WithTop ℕ∞} (hq : 1 ≤ q) :
    radialAdmissibleAt q exterior = radialAdmissibleAt q Set.univ :=
  Set.Subset.antisymm (exterior_radial_subset_whole hq) (whole_radial_subset_exterior hq)

private lemma radial_closed (q : WithTop ℕ∞) (s : Set Space) : IsClosed (radialAdmissibleAt q s) := by
  unfold radialAdmissibleAt
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.mul_const _))

theorem exists_least_radial {q : WithTop ℕ∞} (hq : 1 ≤ q) :
    ∃ c : ℝ, IsLeast (radialAdmissibleAt q Set.univ) c ∧ IsLeast (radialAdmissibleAt q exterior) c := by
  obtain ⟨C,hC⟩ := ExteriorWholeSpace.exists_least_admissibleAt hq
  let S := radialAdmissibleAt q Set.univ
  have hS : IsLeast S (sInf S) := (radial_closed q _).isLeast_csInf
    ⟨C,admissibleAt_subset_radial _ _ hC.1⟩ ⟨0,fun _ h => h.1⟩
  exact ⟨_,hS,radial_constants_eq hq ▸ hS⟩

theorem smooth_radial_pos {C : ℝ} (hC : C ∈ radialAdmissibleAt (⊤ : ℕ∞) Set.univ) : 0 < C := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let u (x : Space) := b (‖x‖^2)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := b.contDiff.comp (contDiff_id.norm_sq ℝ)
  have hc : HasCompactSupport u := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Space) 2)
    intro x hx
    have hx' : 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    apply b.zero_of_le_dist
    change 2 ≤ dist (‖x‖^2) 0
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖x‖-1)]
  have hr : radialOn Set.univ u := fun x _ y _ h => by simp only [u,h]
  have h0 : u 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hc4 : HasCompactSupport (fun x => (u x)^4) :=
    hc.comp_left (g := fun t : ℝ => t^4) (by norm_num)
  have pos : 0 < ∫ x, (u x)^4 :=
    (hu.continuous.pow 4).integral_pos_of_hasCompactSupport_nonneg_nonzero hc4
      (fun x => by positivity) (x := 0) (by simp [h0])
  refine lt_of_le_of_ne hC.1 fun hz => ?_
  have h := hC.2 _ hu hc hr
  simp only [← hz,zero_mul,Measure.restrict_univ] at h
  exact (not_lt_of_ge h) pos

/-- The common positive sharp radial constant is bounded by each admissible unrestricted
whole-space constant. -/
theorem exists_positive_common_radial : ∃ c : ℝ, 0 < c ∧
    IsLeast (radialAdmissibleAt (⊤ : ℕ∞) Set.univ) c ∧
    IsLeast (radialAdmissibleAt (⊤ : ℕ∞) exterior) c ∧
    ∀ C ∈ admissibleAt (⊤ : ℕ∞) Set.univ, c ≤ C := by
  obtain ⟨c,hw,he⟩ := exists_least_radial (q := (⊤ : ℕ∞)) (by norm_cast)
  exact ⟨c,smooth_radial_pos hw.1,hw,he,fun _ hC => hw.2 (admissibleAt_subset_radial _ _ hC)⟩

end ExteriorRadial
#print axioms ExteriorRadial.radial_constants_eq
#print axioms ExteriorRadial.exists_positive_common_radial
