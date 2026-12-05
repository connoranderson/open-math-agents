import HuchtKernel

open PowerSeries
namespace HuchtKernel

abbrev FPS := PowerSeries ℚ
abbrev FPS2 := PowerSeries FPS
noncomputable def A : FPS := mk a
noncomputable def Y : FPS2 := C (X : FPS)
noncomputable def AX : FPS2 := map (C : ℚ →+* FPS) A
noncomputable def AY : FPS2 := C A
noncomputable def coeff2 (F : FPS2) : Bi := fun i j => coeff j (coeff i F)

private theorem coeff_succ_X_mul {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff (n+1) (X * F) = coeff n F := by
  simp

private theorem coeff2_X (F : FPS2) : coeff2 (X*F) = sx (coeff2 F) := by
  funext i j
  cases i with
  | zero => simp [coeff2,sx]
  | succ i => simp [coeff2,sx]

private theorem coeff2_Y (F : FPS2) : coeff2 (Y*F) = sy (coeff2 F) := by
  funext i j
  cases j with
  | zero => simp [coeff2,Y,sy,coeff_C_mul]
  | succ j => simp [coeff2,Y,sy,coeff_C_mul]

private theorem coeff2_sub (F G : FPS2) : coeff2 (F-G) = coeff2 F - coeff2 G := by
  funext i j; simp [coeff2]
private theorem coeff2_add (F G : FPS2) : coeff2 (F+G) = coeff2 F + coeff2 G := by
  funext i j; simp [coeff2]

private theorem coeff2_one : coeff2 1 = oneTerm := by
  funext i j
  cases i <;> cases j <;> simp [coeff2,oneTerm,coeff_one]

private theorem coeff2_tensor : coeff2 (AX*AY) = fun i j => a i * a j := by
  funext i j
  simp [coeff2,AX,AY,A,mul_comm,coeff_map,coeff_C_mul,coeff_mul_C]

/-- Any regular power series satisfying the diagonal quotient for the even/odd kernel
has exactly Hucht's signed rational entries as its coefficients. -/
theorem coefficients_of_series {F : FPS2}
    (h : (X-Y)*(1-X*Y)*F = (1+X)*AX*AY - (1-X*Y)) :
    coeff2 F = c := by
  apply coefficients_of_kernel
  have eq : X*(F-X*(Y*F)) - Y*(F-X*(Y*F)) =
      (AX*AY + X*(AX*AY)) - 1 + X*(Y*1) := by linear_combination h
  have e := congrArg coeff2 eq
  rw [coeff2_sub,coeff2_X,coeff2_Y,coeff2_sub,coeff2_X,coeff2_Y,coeff2_add,
    coeff2_sub,coeff2_add,coeff2_X,coeff2_X,coeff2_Y,coeff2_one,coeff2_tensor] at e
  rw [e]
  funext i j
  cases i <;> simp [sx,prev,add_mul]

private theorem coeff2_injective : Function.Injective coeff2 := by
  intro F G h
  exact PowerSeries.ext fun i => PowerSeries.ext fun j => congrFun (congrFun h i) j

/-- The constant-term-one square-root branch determines a regular formal quotient,
explicitly constructed from the signed entries. -/
noncomputable def kernel : FPS2 := mk fun i => mk (c i)

theorem kernel_identity : (X-Y)*(1-X*Y)*kernel = (1+X)*AX*AY - (1-X*Y) := by
  suffices e : X*(kernel-X*(Y*kernel)) - Y*(kernel-X*(Y*kernel)) =
      (AX*AY + X*(AX*AY)) - 1 + X*(Y*1) by linear_combination e
  apply coeff2_injective
  rw [coeff2_sub,coeff2_X,coeff2_Y,coeff2_sub,coeff2_X,coeff2_Y,coeff2_add,
    coeff2_sub,coeff2_add,coeff2_X,coeff2_X,coeff2_Y,coeff2_one,coeff2_tensor]
  have ec : coeff2 kernel = c := by funext i j; simp [coeff2,kernel]
  rw [ec,kernel_certificate]
  funext i j
  cases i <;> simp [sx,prev,add_mul]

private lemma deriv_a (n : ℕ) : ((n:ℚ)+1)*a (n+1) = ((n:ℚ)-1/2)*a n := by
  cases n with
  | zero => norm_num [a,w]
  | succ n =>
    simp only [a,w,Nat.cast_succ]
    field_simp; ring

private lemma A_ode : (1-X)*derivative ℚ A = -(C (1/2)*A) := by
  ext n
  rw [sub_mul,one_mul,map_sub,map_neg,coeff_C_mul]
  cases n with
  | zero => norm_num [A,coeff_derivative,a,w]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_derivative,coeff_derivative]
    simp only [A,coeff_mk,Nat.cast_succ]
    have e := deriv_a (n+1)
    have f := deriv_a n
    simp only [Nat.cast_succ] at e
    linarith

theorem A_squared : A^2 = 1-X := by
  let U : FPS := A^2
  have ode : (1-X)*derivative ℚ U = -U := by
    dsimp [U]
    rw [pow_two,(derivative ℚ).leibniz]
    simp only [smul_eq_mul]
    have h : (2:FPS) * C (1/2 : ℚ) = 1 := by
      rw [show (2:FPS) = C (2:ℚ) by exact (map_ofNat (C : ℚ →+* FPS) 2).symm,←map_mul]; norm_num
    linear_combination (2*A)*A_ode - A^2*h
  have cc : coeff 0 U = 1 := by simp [U,pow_two,A,a]
  have recur (n : ℕ) : ((n:ℚ)+1)*coeff (n+1) U = ((n:ℚ)-1)*coeff n U := by
    have e := congrArg (coeff n) ode
    rw [sub_mul,one_mul,map_sub,map_neg] at e
    cases n with
    | zero => simp [coeff_derivative] at e ⊢; linarith
    | succ n =>
      rw [coeff_succ_X_mul,coeff_derivative,coeff_derivative] at e
      simp only [Nat.cast_succ] at e ⊢
      linarith
  have van (n : ℕ) : coeff (n+2) U = 0 := by
    induction n with
    | zero => simpa using recur 1
    | succ n ih =>
      have e := recur (n+2)
      rw [ih,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (by positivity)
  apply PowerSeries.ext
  change ∀ n, coeff n U = coeff n (1-X)
  intro n
  rcases n with _|(_|n)
  · simpa using cc
  · have e := recur 0; simpa [cc] using e
  · simpa [PowerSeries.coeff_X] using van n

/-- Subtracting the kernel at t and at -t isolates the odd-t numerator.
This identity works in formal power series, including on the diagonal. -/
theorem project_even_odd {R : Type*} [CommRing R] (s t aS aT g gm : R)
    (hg : (s-t)*(1-s*t)*g = aS*aT-(1-s*t))
    (hm : (s+t)*(1+s*t)*gm = aS*aT-(1+s*t)) :
    (s^2-t^2)*(1-s^2*t^2)*(g-gm) =
      2*t*((1+s^2)*aS*aT-(1-s^2*t^2)) := by
  linear_combination (s+t)*(1+s*t)*hg - (s-t)*(1-s*t)*hm

@[simp] theorem constantCoeff_A : constantCoeff A = 1 := rfl

end HuchtKernel
#print axioms HuchtKernel.coefficients_of_series
#print axioms HuchtKernel.kernel_identity
#print axioms HuchtKernel.A_squared
