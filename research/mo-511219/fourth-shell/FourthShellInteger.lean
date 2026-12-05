import FourthShellScalar
import FourthShellSmall

open AssocThird
namespace AssocFourth

private theorem cast3 (d : ℕ) (h : 3≤d) : (d.choose 3:ℚ)=c3 d := by
  have eq := congrArg (fun x : ℕ => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose d 3)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at eq
  rw [Nat.cast_sub (show 2≤d by omega),Nat.cast_sub (show 1≤d by omega)] at eq
  simp only [Nat.sub_zero,Nat.cast_ofNat,Nat.cast_one] at eq
  norm_num at eq
  unfold c3
  linear_combination -eq/6

private theorem cast4 (d : ℕ) (h : 4≤d) : (d.choose 4:ℚ)=c4 d := by
  have eq := congrArg (fun x : ℕ => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose d 4)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at eq
  rw [Nat.cast_sub (show 3≤d by omega),Nat.cast_sub (show 2≤d by omega),Nat.cast_sub (show 1≤d by omega)] at eq
  simp only [Nat.sub_zero,Nat.cast_ofNat,Nat.cast_one] at eq
  norm_num at eq
  unfold c4
  linear_combination -eq/24

private theorem cast5 (d : ℕ) (h : 5≤d) : (d.choose 5:ℚ)=c5 d := by
  have eq := congrArg (fun x : ℕ => (x:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose d 5)
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial_succ,Nat.factorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at eq
  rw [Nat.cast_sub (show 4≤d by omega),Nat.cast_sub (show 3≤d by omega),Nat.cast_sub (show 2≤d by omega),Nat.cast_sub (show 1≤d by omega)] at eq
  simp only [Nat.sub_zero,Nat.cast_ofNat,Nat.cast_one] at eq
  norm_num at eq
  unfold c5
  linear_combination -eq/120

theorem integer_bounds (d a b W F : ℕ) (e z s₃ s₄ s₅ : ℤ) (hd : 14≤d)
    (ha : a=d-1+b) (hb : 2*b≤d-1) (hw : W≤d-2+3*b)
    (endpoints : F+a+W≤d.choose 2) (extend : F≤2*W) (chain : b=0 → F≤W)
    (subsets : F≤d.choose 4) (elo : (W:ℤ)-b≤e) (ehi : e≤2*(W:ℤ)-b)
    (zlo : -6*(b:ℤ)≤z) (zhi : z≤5*(F:ℤ)) (nonneg : 0 ≤ s₃)
    (eq3 : s₃=Small.third d a e) (eq4 : s₄=Small.fourth d a b W e+z)
    (bound5 : s₅≤Small.fifth d a b W F e+((d:ℤ)-4)*z) : s₃*s₅<s₄^2 := by
  by_cases big : 16≤d
  swap
  · exact Small.strict d a b W F e z s₃ s₄ s₅ (by omega) ha hb hw endpoints extend chain subsets
      elo ehi zlo zhi nonneg eq3 eq4 bound5
  have aa : (a:ℚ)=adj d b := by
    rw [ha,Nat.cast_add,Nat.cast_sub (by omega : 1≤d),Nat.cast_one,adj]
  have ww : (W:ℚ) ≤ cap d b := by
    have h : (W:ℚ)≤((d-2+3*b:ℕ):ℚ) := by exact_mod_cast hw
    simpa only [cap,Nat.cast_add,Nat.cast_sub (by omega : 2≤d),Nat.cast_mul,Nat.cast_ofNat] using h
  have lo : (W:ℚ)-b≤e := by exact_mod_cast elo
  have hi : (e:ℚ)≤2*(W:ℚ)-b := by exact_mod_cast ehi
  have zl : -6*(b:ℚ)≤z := by exact_mod_cast zlo
  have zh : (z:ℚ)≤5*(F:ℚ) := by exact_mod_cast zhi
  have ff : (F:ℚ)≤2*(W:ℚ) := by exact_mod_cast extend
  unfold Small.third at eq3
  unfold Small.fourth at eq4
  unfold Small.fifth at bound5
  have v3 : (s₃:ℚ)=d.choose 3+((d:ℚ)-2)*a+e := by exact_mod_cast eq3
  have v4 : (s₄:ℚ)=d.choose 4+((d-2).choose 2:ℚ)*a+(a.choose 2:ℚ)+
      ((d:ℚ)-4)*e+W-3*b+z := by exact_mod_cast eq4
  have v5 : (s₅:ℚ)≤d.choose 5+((d-2).choose 3:ℚ)*a+((d-3).choose 2:ℚ)*e+
      ((d:ℚ)-4)*((a.choose 2:ℚ)-W-3*b)+((a:ℚ)-2)*e+21*b+
      ((d:ℚ)-3)*(2*(W:ℚ)-e)+32*F+((d:ℚ)-4)*z := by exact_mod_cast bound5
  rw [cast3 d (by omega)] at v3
  rw [cast4 d (by omega),Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub (by omega : 2≤d),
    Nat.cast_ofNat] at v4
  rw [cast5 d (by omega),cast3 (d-2) (by omega),Nat.cast_choose_two,Nat.cast_choose_two,
    Nat.cast_sub (by omega : 2≤d),Nat.cast_sub (by omega : 3≤d),Nat.cast_ofNat,Nat.cast_ofNat] at v5
  have result := strict_of_bounds d b W ((e:ℚ)+b) ((z:ℚ)+6*b) s₃ s₄ s₅ big (by omega)
    (by positivity) ww (by linarith) (by linarith) (by linarith) (by linarith)
    (by
      unfold T
      rw [←aa,v3]
      ring)
    (by
      unfold L
      rw [←aa,v4]
      unfold c2
      ring)
    (by
      unfold U K
      rw [←aa]
      unfold c2 at *
      nlinarith only [v5,ff])
  exact_mod_cast result

end AssocFourth
#print axioms AssocFourth.integer_bounds
