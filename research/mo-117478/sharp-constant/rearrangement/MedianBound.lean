import EnergyMedian
import OMAStatements.S_mo_117478

open MeasureTheory OMA.S_mo_117478 ExteriorMedian
namespace ExteriorSharpness

/-- An energy bisection costs at most half of the whole-space denominator, irrespective
of how the plane divides the square mass. -/
theorem denominator_halves (a b e : ℝ) (ha : 0≤a) (hb : 0≤b) (_he : 0≤e) :
    2*(den a e + den b e) ≤ den (a+b) (2*e) := by
  have one := Real.sq_sqrt ha
  have two := Real.sq_sqrt hb
  have sum := Real.sq_sqrt (add_nonneg ha hb)
  have root := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have cs : Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt (a+b) := by
    have hs : (Real.sqrt a+Real.sqrt b)^2 ≤ (Real.sqrt 2*Real.sqrt (a+b))^2 := by
      rw [mul_pow,root,sum]
      nlinarith [sq_nonneg (Real.sqrt a-Real.sqrt b)]
    exact le_of_sq_le_sq hs (by positivity)
  have scale : (Real.sqrt 2)^3=2*Real.sqrt 2 := by
    calc _ = (Real.sqrt 2)^2 * Real.sqrt 2 := by ring
         _ = _ := by rw [root]
  unfold den
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_pow,scale]
  calc
    _ = (Real.sqrt a+Real.sqrt b)*(2*(Real.sqrt e)^3) := by ring
    _ ≤ (Real.sqrt 2*Real.sqrt (a+b))*(2*(Real.sqrt e)^3) :=
      mul_le_mul_of_nonneg_right cs (by positivity)
    _ = _ := by ring

/-- If a nonnegative multiple of the whole denominator is exceeded, at least
one side of an energy-bisecting plane exceeds twice that multiple. -/
theorem favorable_side (F M E : ExteriorMedian.Space→ℝ)
    (iF : Integrable F) (iM : Integrable M) (iE : Integrable E) (sE : HasCompactSupport E)
    (hm : ∀ x,0≤M x) (he : ∀ x,0≤E x) {r : ℝ} (hr : 0≤r)
    (beats : r*den (∫ x,M x) (∫ x,E x) < ∫ x,F x) :
    ∃ (t : ℝ) (positiveSide : Bool),
      let s := if positiveSide then right t else left t
      ((2*r)*den (∫ x in s,M x) (∫ x in s,E x) < ∫ x in s,F x) ∧
      (∫ x in s,E x)=(∫ x,E x)/2 := by
  have en : 0 ≤ ∫ x,E x := integral_nonneg he
  obtain ⟨t,el,er⟩ := median iE sE en
  have l := split_integral iF t
  have m := split_integral iM t
  have dl := denominator_halves (∫ x in left t,M x) (∫ x in right t,M x) ((∫ x,E x)/2)
    (integral_nonneg hm) (integral_nonneg hm) (by linarith)
  rw [m,show 2*((∫ x,E x)/2)=∫ x,E x by ring,←el] at dl
  have eqLR := er.trans el.symm
  by_cases h : (2*r)*den (∫ x in left t,M x) (∫ x in left t,E x) < ∫ x in left t,F x
  · exact ⟨t,false,h,el⟩
  · refine ⟨t,true,?_,er⟩
    change (2*r)*den (∫ x in right t,M x) (∫ x in right t,E x) < ∫ x in right t,F x
    rw [eqLR]
    linarith [mul_le_mul_of_nonneg_left dl hr]

end ExteriorSharpness
#print axioms ExteriorSharpness.favorable_side
