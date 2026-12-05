import Mathlib

open MeasureTheory Set
open scoped ENNReal
namespace HuchtQuartic

lemma pair_sum {α β : Type*} (a : α → ℝ≥0∞) (b : β → ℝ≥0∞) :
    (∑' x : α×β, a x.1*b x.2) = (∑' i, a i)*(∑' j,b j) := by
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

/-- Regroup four copies of a positive series by the sum of their integer degrees. -/
lemma quartic_evaluate {ι : Type*} (w : ι → ℝ≥0∞) (d : ι → ℕ) (x : ℝ≥0∞) (p : ℕ → ℝ≥0∞)
    (coeff : ∀ n : ℕ, (∑' z : {z : (ι×ι)×(ι×ι) // (d z.1.1+d z.1.2)+(d z.2.1+d z.2.2)=n},
      (w z.val.1.1*w z.val.1.2)*(w z.val.2.1*w z.val.2.2)) = p n) :
    (∑' i, w i*x^(d i))^4 = ∑' n, p n*x^n := by
  let f := fun i => w i*x^(d i)
  let v := fun j : ι×ι => f j.1*f j.2
  let deg := fun z : (ι×ι)×(ι×ι) => (d z.1.1+d z.1.2)+(d z.2.1+d z.2.2)
  let weight := fun z : (ι×ι)×(ι×ι) => (w z.1.1*w z.1.2)*(w z.2.1*w z.2.2)
  have mul (z : (ι×ι)×(ι×ι)) : v z.1*v z.2 = weight z*x^(deg z) := by
    simp only [v,f,weight,deg,pow_add]
    ring
  calc
    _ = (∑' j, v j)*(∑' j,v j) := by
      dsimp only [v]
      rw [pair_sum f f]
      dsimp only [f]
      ring
    _ = ∑' z : (ι×ι)×(ι×ι), v z.1*v z.2 := (pair_sum v v).symm
    _ = ∑' z, weight z*x^(deg z) := tsum_congr mul
    _ = ∑' n, ∑' z : deg ⁻¹' {n}, weight z.val*x^(deg z.val) :=
      (ENNReal.tsum_fiberwise _ deg).symm
    _ = _ := by
      apply tsum_congr
      intro n
      have e (z : deg ⁻¹' {n}) : deg z.val = n := z.property
      simp_rw [e]
      rw [ENNReal.tsum_mul_right]
      exact congrArg (· * x^n) (coeff n)

/-- A fourth-power identity for nonnegative coefficients yields a genuine
unconditional sum after evaluation, including summability of its terms. -/
lemma hasSum_of_quartic {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0≤w i) (d : ι → ℕ)
    {x P : ℝ} (hx : 0≤x) (hP : 0≤P)
    (part : HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n):ℝ)*x^n) P⁻¹)
    (coeff : ∀ n : ℕ, (∑' z : {z : (ι×ι)×(ι×ι) // (d z.1.1+d z.1.2)+(d z.2.1+d z.2.2)=n},
      (ENNReal.ofReal (w z.val.1.1)*ENNReal.ofReal (w z.val.1.2))*
      (ENNReal.ofReal (w z.val.2.1)*ENNReal.ofReal (w z.val.2.2))) = Fintype.card (Nat.Partition n)) :
    HasSum (fun i => w i*x^(d i)) (P^(-(1/4 : ℝ))) := by
  let a (i : ι) := ENNReal.ofReal (w i*x^(d i))
  have terms (i : ι) : a i = ENNReal.ofReal (w i)*(ENNReal.ofReal x)^(d i) := by
    simp [a,ENNReal.ofReal_mul (hw i),ENNReal.ofReal_pow hx]
  have part' := congrArg ENNReal.ofReal part.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) part.summable] at part'
  have hfour : (∑' i,a i)^4=ENNReal.ofReal P⁻¹ := by
    rw [tsum_congr terms]
    apply (quartic_evaluate _ d _ _ coeff).trans
    convert part' using 1
    apply tsum_congr
    intro n
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hx]
    simp
  have finite : (∑' i,a i) ≠ ∞ := by
    intro top
    rw [top] at hfour
    simp at hfour
  have realSum := ENNReal.hasSum_toReal finite
  have hpow := congrArg ENNReal.toReal hfour
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr hP)] at hpow
  have root : (∑' i,a i).toReal = P^(-(1/4 : ℝ)) := by
    apply (pow_left_inj₀ ENNReal.toReal_nonneg (Real.rpow_nonneg hP _) (by decide : 4≠0)).mp
    rw [hpow,← Real.rpow_mul_natCast hP]
    norm_num [Real.rpow_neg_one]
  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.ne_top_of_tsum_ne_top finite i),root] at realSum
  simpa only [a,ENNReal.toReal_ofReal (mul_nonneg (hw _) (pow_nonneg hx _))] using realSum

end HuchtQuartic
#print axioms HuchtQuartic.hasSum_of_quartic
