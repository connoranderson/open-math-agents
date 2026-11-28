import OMAStatements.S_mo_350545

/-!
# From an open sector to angular monotonicity

Gauss–Lucas treats the convex region obtained from conjugation symmetry. The remaining
acute zero-free sectors are reduced to the radial argument monotonicity in Vilmos Totik,
Critical points of polynomials, Theorems 21 and 23, and the holomorphic open mapping theorem.
The general sector result was established by Blagovest and Hristo Sendov.

Credit: @connoranderson
-/

namespace OMA.S_mo_350545
open Real

private lemma outside_iff_norm {α : ℝ} (hα : π / 2 ≤ α) (hπ : α < π) (z : ℂ) (hz : z ≠ 0) :
    α < |z.arg| ↔ z.re < Real.cos α * ‖z‖ := by
  have hmem : α ∈ Set.Icc 0 π := ⟨by linarith [Real.pi_pos], hπ.le⟩
  have hzmem : |z.arg| ∈ Set.Icc 0 π := ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩
  have hc := Real.strictAntiOn_cos.lt_iff_gt hzmem hmem
  rw [Real.cos_abs, Complex.cos_arg hz, div_lt_iff₀ (norm_pos_iff.mpr hz)] at hc
  exact hc.symm

/-- The complement of the closed central angular sector, together with its apex,
is convex when the sector half-angle is between a right and a straight angle. -/
theorem outside_arg_convex {α : ℝ} (hα : π / 2 ≤ α) (hπ : α < π) :
    Convex ℝ {z : ℂ | z = 0 ∨ α < |z.arg|} := by
  let S := {z : ℂ | z = 0 ∨ z.re < Real.cos α * ‖z‖}
  have hs : {z : ℂ | z = 0 ∨ α < |z.arg|} = S := by
    ext z
    by_cases hz : z=0
    · simp [S,hz]
    · simp [S,hz,outside_iff_norm hα hπ z hz]
  rw [hs]
  have hc : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hα (by linarith [Real.pi_pos])
  have hsum {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : x+y ∈ S := by
    rcases hx with rfl|hx
    · simpa using hy
    rcases hy with rfl|hy
    · simpa [S] using Or.inr hx
    right
    calc
      (x+y).re = x.re + y.re := rfl
      _ < Real.cos α * (‖x‖+‖y‖) := by rw [mul_add]; exact add_lt_add hx hy
      _ ≤ Real.cos α * ‖x+y‖ := mul_le_mul_of_nonpos_left (norm_add_le x y) hc
  have hscale {a : ℝ} {x : ℂ} (ha : 0<a) (hx : x ∈ S) : a • x ∈ S := by
    rcases hx with rfl|hx
    · left; exact smul_zero _
    right
    simpa [Complex.smul_re,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_left_comm]
      using mul_lt_mul_of_pos_left hx ha
  exact convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ => hsum (hscale ha hx) (hscale hb hy)

end OMA.S_mo_350545


open Real ComplexConjugate Polynomial
namespace OMA.S_mo_350545

theorem small_sector {φ : ℝ} (hφ : φ ≤ π) (z : ℂ) :
    sector φ z ∧ sector φ (conj z) ↔ (0 < φ ∧ z = 0) := by
  by_cases hz : z = 0
  · simp [hz, sector]
  have hcz : conj z ≠ 0 := by simpa using hz
  have hr := Complex.neg_pi_lt_arg z
  have hs := Complex.arg_le_pi z
  have hp := Real.pi_pos
  simp only [sector, angle, hz, hcz, false_or, and_false, iff_false, Complex.arg_conj]
  split_ifs <;> push Not <;> intros <;> grind

theorem large_sector {φ : ℝ} (hφ : π < φ) (hm : φ ≤ 2*π) (z : ℂ) :
    sector φ z ∧ sector φ (conj z) ↔ (z = 0 ∨ 2*π-φ < |z.arg|) := by
  have hp := Real.pi_pos
  have hpos : 0 < φ := by linarith
  by_cases hz : z = 0
  · simp [hz, sector, hpos]
  have hcz : conj z ≠ 0 := by simpa using hz
  have hr := Complex.neg_pi_lt_arg z
  have hs := Complex.arg_le_pi z
  simp only [sector, angle, hz, hcz, false_or, hpos, true_and, Complex.arg_conj, abs]
  split_ifs <;> rw [max_def] <;> split_ifs <;> constructor <;> intro h <;>
    (try obtain ⟨⟨_, _⟩, _, _⟩ := h) <;> (repeat' apply And.intro) <;> linarith

theorem real_gauss_lucas (p : ℝ[X]) (hp : 0 < p.natDegree) (s : Set ℂ)
    (hc : Convex ℝ s) (hr : ∀ z : ℂ, aeval z p = 0 → z ∈ s) :
    ∀ z : ℂ, aeval z p.derivative = 0 → z ∈ s := by
  let P := p.map (algebraMap ℝ ℂ)
  have hd : 0 < P.natDegree := by simpa [P] using hp
  have he : P.derivative ≠ 0 := derivative_ne_zero.mpr hd.ne'
  have hs : P.rootSet ℂ ⊆ s := by
    intro z hz
    exact hr z (by simpa [P, coe_aeval_eq_eval, eval_map_algebraMap] using (mem_rootSet.mp hz).2)
  intro z hz
  apply convexHull_min hs hc
  apply P.rootSet_derivative_subset_convexHull_rootSet (natDegree_pos_iff_degree_pos.mp hd)
  apply mem_rootSet.mpr
  refine ⟨he, ?_⟩
  simpa [P, coe_aeval_eq_eval, derivative_map, eval_map_algebraMap] using hz

theorem poly_positive_real {p : ℝ[X]} (hp : p ≠ 0) (hn : ∀ k, 0 ≤ p.coeff k)
    {x : ℝ} (hx : 0 < x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (hn _) (pow_nonneg hx.le i)
  · refine ⟨p.natDegree, Finset.mem_range.mpr (by omega), mul_pos ?_ (pow_pos hx _)⟩
    exact lt_of_le_of_ne (hn _) (leadingCoeff_ne_zero.mpr hp).symm

theorem critical_arg_ne_zero {p : ℝ[X]} (hp : 0 < p.natDegree) (hn : ∀ k, 0 ≤ p.coeff k)
    {z : ℂ} (hz : z ≠ 0) (hd : aeval z p.derivative = 0) : z.arg ≠ 0 := by
  intro ha
  obtain ⟨hre,him⟩ := Complex.arg_eq_zero_iff.mp ha
  have he : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
  have hpos : 0 < z.re := lt_of_le_of_ne hre (fun h => hz (by rw [← he, ← h]; simp))
  have hcoeff : ∀ k, 0 ≤ p.derivative.coeff k := by
    intro k
    rw [coeff_derivative]
    exact mul_nonneg (hn _) (by positivity)
  have h := poly_positive_real (derivative_ne_zero.mpr hp.ne') hcoeff hpos
  rw [← he, ← RCLike.ofReal_eq_complex_ofReal, aeval_ofReal] at hd
  exact h.ne' (Complex.ofReal_eq_zero.mp hd)

end OMA.S_mo_350545


open Real Polynomial Filter Topology ComplexConjugate
namespace OMA.S_mo_350545

theorem strengthen_angle_set (s : Finset ℂ) (α b : ℝ) (hb : α < b)
    (hs : ∀ z ∈ s, z = 0 ∨ α < |z.arg|) :
    ∃ β, α < β ∧ β < b ∧ ∀ z ∈ s, z = 0 ∨ β < |z.arg| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(α+b)/2, by linarith, by linarith, by simp⟩
  | insert x s hx ih =>
    obtain ⟨c,hc,hb',hr⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    rcases hs x (Finset.mem_insert_self ..) with hz | ha
    · refine ⟨c,hc,hb',?_⟩
      intro z h
      rcases Finset.mem_insert.mp h with rfl|hm
      · exact Or.inl hz
      · exact hr z hm
    · obtain ⟨β,hl,hu⟩ := exists_between (lt_min hc ha)
      refine ⟨β,hl,(hu.trans_le (min_le_left ..)).trans hb',?_⟩
      intro z h
      rcases Finset.mem_insert.mp h with rfl|hm
      · exact Or.inr (hu.trans_le (min_le_right ..))
      · exact (hr z hm).imp_right fun e => (hu.trans_le (min_le_left ..)).trans e

theorem strengthen_roots {p : ℝ[X]} (hp : p ≠ 0) {α b : ℝ} (hab : α < b)
    (hr : ∀ z : ℂ, aeval z p = 0 → z = 0 ∨ α < |z.arg|) :
    ∃ β, α < β ∧ β < b ∧ ∀ z : ℂ, aeval z p = 0 → z = 0 ∨ β < |z.arg| := by
  classical
  let s := (p.rootSet_finite ℂ).toFinset
  have hs (z : ℂ) : z ∈ s ↔ aeval z p = 0 := by
    simp [s,mem_rootSet_of_ne hp]
  obtain ⟨β,hl,hu,h⟩ := strengthen_angle_set s α b hab (fun z hz => hr z ((hs z).mp hz))
  exact ⟨β,hl,hu,fun z hz => h z ((hs z).mpr hz)⟩

theorem drop_zero_roots
    (core : ∀ (p : ℝ[X]) (β : ℝ), (∀ k, 0 ≤ p.coeff k) → 0 < p.coeff 0 →
      0 < β → β < π/2 → (∀ z : ℂ, aeval z p = 0 → β < |z.arg|) →
      ∀ z : ℂ, 0 < z.arg → z.arg < β → 0 ≤ (z * aeval z p.derivative / aeval z p).im)
    (p : ℝ[X]) (β : ℝ) (hn : ∀ k, 0 ≤ p.coeff k) (hb : 0 < β) (hβ : β < π/2)
    (hr : ∀ z : ℂ, aeval z p = 0 → z = 0 ∨ β < |z.arg|)
    (z : ℂ) (ha : 0 < z.arg) (hu : z.arg < β) : 0 ≤ (z * aeval z p.derivative / aeval z p).im := by
  have hz : z ≠ 0 := fun e => by simp [e] at ha
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases c0 : p.coeff 0 = 0
    · by_cases h0 : p.natDegree = 0
      · have he := eq_C_of_natDegree_eq_zero h0
        rw [c0,map_zero] at he
        simp [he]
      let q := p.divX
      have he : X * q = p := by simpa only [q,c0,map_zero,add_zero] using X_mul_divX_add p
      have hq : ∀ w : ℂ, aeval w q = 0 → w = 0 ∨ β < |w.arg| := by
        intro w hw
        exact hr w (by rw [← he, map_mul,hw,mul_zero])
      have hqz : aeval z q ≠ 0 := fun h => hu.not_gt (by simpa [abs_of_pos ha] using (hq z h).resolve_left hz)
      have hlt : q.natDegree < n := by dsimp [q]; rw [natDegree_divX_eq_natDegree_tsub_one]; omega
      have hi := ih q.natDegree hlt q (fun k => by simpa [q] using hn (k+1)) hq rfl
      have eq : z * aeval z p.derivative / aeval z p =
          1 + z * aeval z q.derivative / aeval z q := by
        rw [← he,derivative_mul]
        simp only [derivative_X, one_mul, map_add, map_mul, aeval_X]
        field_simp
      simpa [eq] using hi
    · have hc := lt_of_le_of_ne (hn 0) (Ne.symm c0)
      apply core p β hn hc hb hβ _ z ha hu
      intro w hw
      apply (hr w hw).resolve_left
      rintro rfl
      exact c0 (by simpa [aeval_def] using hw)

end OMA.S_mo_350545

namespace OMA.R_mo_350545_R1
open Real Polynomial Filter Topology ComplexConjugate OMA.S_mo_350545

/-- The ray argument of a polynomial with positive constant coefficient has nonnegative
radial derivative inside any acute zero-free sector, expressed as a logarithmic derivative. -/
def H1 : Prop := ∀ (p : ℝ[X]) (β : ℝ), (∀ k, 0 ≤ p.coeff k) → 0 < p.coeff 0 →
    0 < β → β < π/2 → (∀ z : ℂ, aeval z p = 0 → β < |z.arg|) →
    ∀ z : ℂ, 0 < z.arg → z.arg < β → 0 ≤ (z * aeval z p.derivative / aeval z p).im

/-- A logarithmic derivative that stays in the closed upper half-plane near a regular
nonzero point cannot vanish there, by the open mapping theorem. -/
def H2 : Prop := ∀ (p : ℝ[X]), 0 < p.natDegree → ∀ z : ℂ,
    z ≠ 0 → aeval z p ≠ 0 →
    (∀ᶠ w in 𝓝 z, 0 ≤ (w * aeval w p.derivative / aeval w p).im) →
    aeval z p.derivative ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_350545.main := by
  intro core hop p φ hp hn hφ hm roots z hd
  have hconj (p : ℝ[X]) (w : ℂ) (h : aeval w p = 0) : aeval (conj w) p = 0 := by
    rw [aeval_conj, h, map_zero]
  have hrs (w : ℂ) (h : aeval w p = 0) := And.intro (roots w h) (roots _ (hconj p w h))
  by_cases hs : φ ≤ π
  · let s := {w : ℂ | 0 < φ ∧ w = 0}
    have hc : Convex ℝ s := by
      by_cases h : 0 < φ
      · simp [s,h]
      · simpa [s,h] using (convex_empty (𝕜 := ℝ) (E := ℂ))
    have hr (w : ℂ) (h : aeval w p = 0) : w ∈ s := (small_sector hs w).mp (hrs w h)
    exact ((small_sector hs z).mpr (real_gauss_lucas p hp s hc hr z hd)).1
  let α := 2*π-φ
  have hφ' : π < φ := lt_of_not_ge hs
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have haπ : α < π := by dsimp [α]; linarith
  have hr (w : ℂ) (h : aeval w p = 0) : w = 0 ∨ α < |w.arg| := (large_sector hφ' hm w).mp (hrs w h)
  apply ((large_sector hφ' hm z).mpr _).1
  by_cases hc : π/2 ≤ α
  · exact real_gauss_lucas p hp _ (outside_arg_convex hc haπ) hr z hd
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  have harg := critical_arg_ne_zero hp hn hz hd
  obtain ⟨β,hab,hb,hrβ⟩ := strengthen_roots (ne_zero_of_natDegree_gt hp) (lt_of_not_ge hc) hr
  have hβ := hα.trans_lt hab
  have upper (w : ℂ) (hw : w ≠ 0) (hwd : aeval w p.derivative = 0) (ha : 0 < w.arg) : α < w.arg := by
    by_contra! hle
    have hu := hle.trans_lt hab
    have hnr : aeval w p ≠ 0 := fun h =>
      ((hrβ w h).resolve_left hw).not_ge (by simpa [abs_of_pos ha] using hu.le)
    have hsl : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [Real.pi_pos],hw⟩
    have hcont := Complex.continuousAt_arg hsl
    have hlow := hcont.eventually (lt_mem_nhds ha)
    have hhigh := hcont.eventually (gt_mem_nhds hu)
    apply hop p hp w hw hnr _ hwd
    filter_upwards [hlow,hhigh] with a h1 h2
    exact drop_zero_roots core p β hn hβ hb hrβ a h1 h2
  rcases lt_or_gt_of_ne harg with ha|ha
  · have hcz : conj z ≠ 0 := by simpa using hz
    have e : (conj z).arg = -z.arg := by rw [Complex.arg_conj, if_neg (by linarith [Real.pi_pos])]
    have h := upper (conj z) hcz (hconj p.derivative z hd) (by rw [e]; linarith)
    simpa [e,abs_of_neg ha] using h
  · simpa [abs_of_pos ha] using upper z hz hd ha

end OMA.R_mo_350545_R1
