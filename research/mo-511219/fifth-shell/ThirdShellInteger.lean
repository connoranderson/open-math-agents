import ThirdShellScalar

/-! Integer shell-count interface for the universal third-shell scalar bound. -/
namespace AssocThird

private theorem cast_choose3 (d : ℕ) (h : 3≤d) : (d.choose 3 : ℚ)=c3 d := by
  have e := congrArg (fun x : ℕ => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose d 3)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
    Nat.factorial_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at e
  rw [Nat.cast_sub (show 2≤d by omega),Nat.cast_sub (show 1≤d by omega)] at e
  simp only [Nat.sub_zero, Nat.cast_ofNat, Nat.cast_one] at e
  norm_num at e
  unfold c3
  linear_combination -e/6

private theorem cast_choose4 (d : ℕ) (h : 4≤d) : (d.choose 4 : ℚ)=c4 d := by
  have e := congrArg (fun x : ℕ => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose d 4)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
    Nat.factorial_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at e
  rw [Nat.cast_sub (show 3≤d by omega),Nat.cast_sub (show 2≤d by omega),
    Nat.cast_sub (show 1≤d by omega)] at e
  simp only [Nat.sub_zero, Nat.cast_ofNat, Nat.cast_one] at e
  norm_num at e
  unfold c4
  linear_combination -e/24

theorem integer_bounds (d a b W : ℕ) (E s₂ s₃ s₄ : ℤ)
    (hd : 10≤d) (ha : a=d-1+b) (hb : 2*b≤d-1) (hw : W≤d-2+3*b)
    (e₀ : -(b:ℤ)≤E) (e₁ : E≤2*(W:ℤ)-b)
    (h₂ : s₂=d.choose 2+(a:ℤ))
    (h₃ : s₃=d.choose 3+((d:ℤ)-2)*a+E)
    (h₄ : s₄≤d.choose 4+((d-2).choose 2:ℤ)*a+a.choose 2+((d:ℤ)-3)*E+10*W-2*b) :
    s₂*s₄<s₃^2 := by
  have aa : (a:ℚ)=(d:ℚ)-1+b := by
    rw [ha,Nat.cast_add,Nat.cast_sub (show 1≤d by omega),Nat.cast_one]
  have ww : (W:ℚ)≤(d:ℚ)-2+3*b := by
    have t : (W:ℚ)≤((d-2+3*b:ℕ):ℚ) := by exact_mod_cast hw
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 2≤d by omega)] using t
  have low : -(b:ℚ)≤E := by exact_mod_cast e₀
  have high : (E:ℚ)≤2*(W:ℚ)-b := by exact_mod_cast e₁
  have two : (s₂:ℚ)=(d.choose 2:ℚ)+a := by exact_mod_cast h₂
  have three : (s₃:ℚ)=(d.choose 3:ℚ)+((d:ℚ)-2)*a+E := by exact_mod_cast h₃
  have four : (s₄:ℚ)≤(d.choose 4:ℚ)+((d-2).choose 2:ℚ)*a+a.choose 2+
      ((d:ℚ)-3)*E+10*W-2*b := by exact_mod_cast h₄
  have result := strict_of_bounds d b E s₂ s₃ s₄ hd (by omega) low
    (by unfold paths; linarith)
    (by rw [two,Nat.cast_choose_two,aa];rfl)
    (by rw [three,cast_choose3 d (by omega),aa];unfold baseThird pairs;ring)
    (by
      rw [cast_choose4 d (by omega),Nat.cast_choose_two,Nat.cast_choose_two,
        Nat.cast_sub (show 2≤d by omega),Nat.cast_ofNat,aa] at four
      unfold baseFourth c2 pairs paths
      nlinarith)
  exact_mod_cast result

end AssocThird
#print axioms AssocThird.integer_bounds
