import Mathlib

namespace HuchtKernel

/-- Central binomial coefficients divided by powers of four. -/
def w : ℕ → ℚ
  | 0 => 1
  | n+1 => w n * (2*(n:ℚ)+1)/(2*((n:ℚ)+1))

/-- Coefficients of the square root of 1-x. -/
def a : ℕ → ℚ
  | 0 => 1
  | n+1 => -w n/(2*((n:ℚ)+1))

private def gap (i j : ℕ) : ℚ := 2*(i:ℚ)-2*(j:ℚ)-1
private theorem gap_ne (i j : ℕ) : gap i j ≠ 0 := by
  intro h
  unfold gap at h
  have e : 2*(i:ℚ) = 2*j+1 := by linarith
  have e' : 2*i = 2*j+1 := by exact_mod_cast e
  omega

/-- The even/odd coefficients of the antisymmetric kernel, with the uniform negative sign. -/
def c (i j : ℕ) : ℚ :=
  -((4*(i:ℚ)+1)*(2*(j:ℚ)+1)*w i*w j)/(2*gap i j*((i:ℚ)+j+1))

abbrev Bi := ℕ → ℕ → ℚ

/-- Multiplication by the first or second formal variable on coefficient arrays. -/
def sx (f : Bi) : Bi
  | 0, _ => 0
  | i+1,j => f i j

def sy (f : Bi) : Bi
  | _,0 => 0
  | i,j+1 => f i j

def prev (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => f i

def oneTerm (i j : ℕ) : ℚ := if i=0 ∧ j=0 then 1 else 0

/-- Coefficientwise defining identity (x-y)(1-xy)C = (1+x)A(x)A(y)-(1-xy). -/
theorem kernel_certificate :
    sx (c - sx (sy c)) - sy (c - sx (sy c)) =
      fun i j => (a i + prev a i)*a j - oneTerm i j + sx (sy oneTerm) i j := by
  funext i j
  rcases i with _|(_|i) <;> rcases j with _|(_|j)
  all_goals simp only [Pi.sub_apply,sx,sy,prev,oneTerm,Nat.succ_ne_zero,and_false,false_and,
    if_false,true_and,if_true, true_and, a,c,w]
  all_goals try norm_num
  all_goals field_simp (disch := first | exact gap_ne _ _ | positivity | norm_num [gap])
  all_goals (try simp only [gap,Nat.cast_succ]); ring

private theorem cross_injective {f g : Bi} (h : sx f - sy f = sx g - sy g) : f = g := by
  funext i j
  induction j generalizing i with
  | zero =>
    have eq := congrFun (congrFun h (i+1)) 0
    simpa [sx,sy] using eq
  | succ j ih =>
    have eq := congrFun (congrFun h (i+1)) (j+1)
    simp only [Pi.sub_apply,sx,sy] at eq
    linarith [ih (i+1)]

private theorem diag_injective {f g : Bi} (h : f-sx (sy f) = g-sx (sy g)) : f=g := by
  funext i j
  induction i generalizing j with
  | zero =>
    have e := congrFun (congrFun h 0) j
    simpa [sx] using e
  | succ i ih =>
    cases j with
    | zero =>
      have e := congrFun (congrFun h (i+1)) 0
      simpa [sx,sy] using e
    | succ j =>
      have e := congrFun (congrFun h (i+1)) (j+1)
      simp only [Pi.sub_apply,sx,sy] at e
      linarith [ih j]

/-- Uniqueness of the regular two-variable series at the apparent diagonal pole. -/
theorem coefficients_of_kernel {f : Bi}
    (h : sx (f - sx (sy f)) - sy (f - sx (sy f)) =
      fun i j => (a i + prev a i)*a j - oneTerm i j + sx (sy oneTerm) i j) :
    f = c := diag_injective (cross_injective (h.trans kernel_certificate.symm))

theorem w_product (n : ℕ) : w n = ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1)) := by
  induction n with
  | zero => simp [w]
  | succ n ih => rw [w,Finset.prod_range_succ,←ih]; ring

theorem c_hucht (i j : ℕ) : c i j =
    -(w i*((i:ℚ)+1/4) * ((2*(j:ℚ)+1)*w j) /
      (((i:ℚ)+1/4)^2-((j:ℚ)+3/4)^2)) := by
  have h : ((i:ℚ)+1/4)^2-((j:ℚ)+3/4)^2 = gap i j*((i:ℚ)+j+1)/2 := by unfold gap; ring
  rw [h]
  unfold c
  field_simp (disch := first | exact gap_ne _ _ | positivity)
  ring

end HuchtKernel
#print axioms HuchtKernel.coefficients_of_kernel
#print axioms HuchtKernel.c_hucht
