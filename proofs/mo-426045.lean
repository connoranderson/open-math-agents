import OMAStatements.S_mo_426045

/-! Exact error envelope for AB_IM’s MathOverflow question 426045.
Credit: @connoranderson. -/

namespace OMA.S_mo_426045
open Metric Set

private lemma necessary {X : Type*} [MetricSpace X] {K : Set X} {s ε : ℝ} {f : X → ℝ}
    (herr : UniformError K ε f) (x : X) (hx : f x ≤ s) : infDist x K < s+ε := by
  obtain ⟨δ,hδε,hδ⟩ := herr
  linarith [(abs_le.mp (hδ x)).1]

private lemma envelope {X : Type*} [MetricSpace X] (K : Set X) (s ε : ℝ) (hs : 0 ≤ s) (hε : 0<ε) (x : X) :
    infDist x K < s+ε ↔ ∃ f : X → ℝ, LipschitzWith 1 f ∧
      (∀ y,0 ≤ f y) ∧ (∀ y∈K,f y=0) ∧ UniformError K ε f ∧ f x ≤ s := by
  constructor
  · intro hx
    let δ := max 0 (infDist x K - s)
    have hδ : 0 ≤ δ := le_max_left _ _
    have hδε : δ<ε := max_lt hε (by linarith)
    let f (y : X) := max 0 (infDist y K - δ)
    have hl : LipschitzWith 1 (fun y : X => infDist y K - δ) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa [Real.dist_eq] using (lipschitz_infDist_pt K).dist_le_mul u v
    refine ⟨f,hl.const_max 0,fun y => le_max_left _ _,?_,⟨δ,hδε,?_⟩,?_⟩
    · intro y hy
      simp [f,infDist_zero_of_mem hy,neg_nonpos.mpr hδ]
    · intro y
      have hlow : infDist y K-δ ≤ f y := le_max_right _ _
      have hhigh : f y ≤ infDist y K := max_le infDist_nonneg (sub_le_self _ hδ)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · exact max_le hs (by linarith [show infDist x K - s ≤ δ from le_max_right _ _])
  · rintro ⟨f,_,_,_,herr,hx⟩
    exact necessary herr x hx

private lemma criterion {X : Type*} [MetricSpace X] (K Y : Set X) (s ε : ℝ) (hs : 0 ≤ s) (hε : 0<ε) :
    Safe K Y s ε ↔ {x | infDist x K < s+ε} ⊆ Y := by
  constructor
  · intro h x hx
    obtain ⟨f,hl,hpos,_,herr,hx'⟩ := (envelope K s ε hs hε x).mp hx
    exact h f hl.continuous.lowerSemicontinuous hpos herr ⟨x,hx'⟩ hx'
  · intro h f _ _ herr _ x hx
    exact h (necessary herr x hx)

end OMA.S_mo_426045

theorem OMA.solution : type_of% @OMA.S_mo_426045.main := by
  intro X _ K s ε hs hε
  refine ⟨OMA.S_mo_426045.envelope K s ε hs hε,fun Y => OMA.S_mo_426045.criterion K Y s ε hs hε,?_⟩
  intro Y r hr
  simpa only [add_halves] using OMA.S_mo_426045.criterion K Y (r/2) (r/2) (by positivity) (by positivity)
