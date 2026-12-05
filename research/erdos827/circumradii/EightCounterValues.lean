import EightCounterRing
import GeometryBridge

/-! A concrete ordered sequence of eight squared hyperbola parameters. -/
namespace RectangularCircumradii.CounterEight

def row : Fin 8 → K := ![coords (-2) 0 (-1) 0 1 0 0 0, coords (-3) 0 0 1 0 0 0 0, coords (-1) 1 0 0 0 0 0 0, coords 2 0 (-1) 0 (-2) 0 1 0, coords (-2) 0 1 0 (-2) 0 1 0, coords 1 1 0 0 0 0 0 0, coords 3 0 0 1 0 0 0 0, coords 2 0 1 0 1 0 0 0]
def rev (i : Fin 8) : Fin 8 := ⟨7-i.val,by omega⟩
noncomputable def ev (z : K) : ℝ := field.val z
noncomputable def x (i : Fin 8) : ℝ := ev (row i)

noncomputable def kmul (a b : K) : K := field.times a b
noncomputable def kadd (a b : K) : K := field.plus a b

theorem ev_plus (a b : K) : ev (kadd a b)=ev a+ev b := field.plus_val a b
theorem ev_times (a b : K) : ev (kmul a b)=ev a*ev b := field.times_val a b

theorem prod_one (i : Fin 8) : x i * x (rev i)=1 := by
  have ar : kmul (row i) (row (rev i)) = coords 1 0 0 0 0 0 0 0 := by decide +revert
  change field.val (row i)*field.val (row (rev i)) = 1
  rw [← field.times_val,show field.times (row i) (row (rev i))= _ from ar,val_formula]
  norm_num

theorem x_inv (i : Fin 8) : (x i)⁻¹=x (rev i) := inv_eq_of_mul_eq_one_right (prod_one i)

noncomputable def raw (a b c : Fin 8) : K :=
  kadd (kmul (kmul (row a) (row b)) (row c))
    (kadd (kmul (kmul (row (rev a)) (row (rev b))) (row (rev c)))
      (kadd (kadd (row a) (row (rev a))) (kadd (kadd (row b) (row (rev b))) (kadd (row c) (row (rev c))))))

theorem evaluate (a b c : Fin 8) : F (x a) (x b) (x c) = ev (raw a b c) := by
  simp only [F,h,one_div,mul_inv_rev,x_inv]
  simp only [raw,ev_plus,ev_times,x]
  ac_rfl

theorem val0 : x 0 = (-2) + (-1)*Real.sqrt 5 + (1)*P := by
  change field.val (coords (-2) 0 (-1) 0 1 0 0 0) = _
  rw [val_formula]
  push_cast
  ring

theorem val1 : x 1 = (-3) + (1)*(Real.sqrt 2*Real.sqrt 5) := by
  change field.val (coords (-3) 0 0 1 0 0 0 0) = _
  rw [val_formula]
  push_cast
  ring

theorem val2 : x 2 = (-1) + (1)*Real.sqrt 2 := by
  change field.val (coords (-1) 1 0 0 0 0 0 0) = _
  rw [val_formula]
  push_cast
  ring

theorem val3 : x 3 = (2) + (-1)*Real.sqrt 5 + (-2)*P + (1)*(Real.sqrt 5*P) := by
  change field.val (coords 2 0 (-1) 0 (-2) 0 1 0) = _
  rw [val_formula]
  push_cast
  ring

theorem val4 : x 4 = (-2) + (1)*Real.sqrt 5 + (-2)*P + (1)*(Real.sqrt 5*P) := by
  change field.val (coords (-2) 0 1 0 (-2) 0 1 0) = _
  rw [val_formula]
  push_cast
  ring

theorem val5 : x 5 = (1) + (1)*Real.sqrt 2 := by
  change field.val (coords 1 1 0 0 0 0 0 0) = _
  rw [val_formula]
  push_cast
  ring

theorem val6 : x 6 = (3) + (1)*(Real.sqrt 2*Real.sqrt 5) := by
  change field.val (coords 3 0 0 1 0 0 0 0) = _
  rw [val_formula]
  push_cast
  ring

theorem val7 : x 7 = (2) + (1)*Real.sqrt 5 + (1)*P := by
  change field.val (coords 2 0 1 0 1 0 0 0) = _
  rw [val_formula]
  push_cast
  ring

theorem proper : 0<x 0 ∧ StrictMono x := by
  have r2 := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  have s2 := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
  have p2 : P^2=10+4*Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have rs2 : (Real.sqrt 2*Real.sqrt 5)^2=10 := by rw [mul_pow,r2,s2];norm_num
  have sp2 : (Real.sqrt 5*P)^2=5*(10+4*Real.sqrt 5) := by rw [mul_pow,s2,p2]
  have rp := Real.sqrt_nonneg 2
  have sp := Real.sqrt_nonneg 5
  have pp : 0≤P := Real.sqrt_nonneg _
  have rsp := mul_nonneg rp sp
  have spp := mul_nonneg sp pp
  have l0 : (1414/1000:ℝ)<Real.sqrt 2 := by nlinarith
  have u0 : Real.sqrt 2<(1415/1000:ℝ) := by nlinarith
  have l1 : (2236/1000:ℝ)<Real.sqrt 5 := by nlinarith
  have u1 : Real.sqrt 5<(2237/1000:ℝ) := by nlinarith
  have l2 : (4350/1000:ℝ)<P := by nlinarith
  have u2 : P<(4360/1000:ℝ) := by nlinarith
  have l3 : (3162/1000:ℝ)<(Real.sqrt 2*Real.sqrt 5) := by nlinarith
  have u3 : (Real.sqrt 2*Real.sqrt 5)<(3163/1000:ℝ) := by nlinarith
  have l4 : (9725/1000:ℝ)<(Real.sqrt 5*P) := by nlinarith
  have u4 : (Real.sqrt 5*P)<(9745/1000:ℝ) := by nlinarith
  constructor
  · rw [val0]
    linarith
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change x 0 < x 1
      rw [val0,val1]
      linarith
    · change x 1 < x 2
      rw [val1,val2]
      linarith
    · change x 2 < x 3
      rw [val2,val3]
      linarith
    · change x 3 < x 4
      rw [val3,val4]
      linarith
    · change x 4 < x 5
      rw [val4,val5]
      linarith
    · change x 5 < x 6
      rw [val5,val6]
      linarith
    · change x 6 < x 7
      rw [val6,val7]
      linarith

theorem x_positive (i : Fin 8) : 0<x i := proper.1.trans_le (proper.2.monotone (Fin.zero_le i))

end RectangularCircumradii.CounterEight
