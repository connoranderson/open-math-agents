import InteriorSeries
import Edge
open PowerSeries AssocShell AssocInterior
namespace AssocTail

def cat (i : ℕ) : ℤ := catalan i

theorem cat_nonneg (i : ℕ) : 0 ≤ cat i := by unfold cat; positivity

theorem cat_product (a b : ℕ) : cat a * cat b ≤ cat (a+b) := by
  have vand : a.centralBinom*b.centralBinom ≤ (a+b).centralBinom := by
    unfold Nat.centralBinom
    rw [mul_add,Nat.add_choose_eq]
    exact Finset.single_le_sum (f := fun p : ℕ×ℕ => (2*a).choose p.1 * (2*b).choose p.2)
      (fun _ _ => Nat.zero_le _) (show (a,b)∈Finset.HasAntidiagonal.antidiagonal (a+b) from Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom,
    ←succ_mul_catalan_eq_centralBinom] at vand
  have h : a+b+1 ≤ (a+1)*(b+1) := by nlinarith
  have z := Nat.mul_le_mul_right (catalan a*catalan b) h
  have t : catalan a*catalan b ≤ catalan (a+b) := by
    apply (Nat.le_of_mul_le_mul_left · (show 0 < a+b+1 by omega))
    nlinarith only [z,vand]
  unfold cat
  exact_mod_cast t

theorem cat_rule (i : ℕ) : ((i:ℤ)+2)*cat (i+1)=2*(2*i+1)*cat i := by
  have r := Nat.succ_mul_centralBinom_succ i
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at r
  have h : ((i:ℤ)+1)*(((i:ℤ)+2)*cat (i+1)) = 2*(2*i+1)*(((i:ℤ)+1)*cat i) := by
    unfold cat
    exact_mod_cast r
  apply mul_left_cancel₀ (show (i:ℤ)+1 ≠ 0 by positivity)
  linear_combination h

theorem cat_ge_three {i : ℕ} (large : 4 ≤ i) : 3*cat i ≤ cat (i+1) := by
  have h : ((i:ℤ)+2)*3 ≤ 2*(2*i+1) := by omega
  have b := mul_le_mul_of_nonneg_right h (cat_nonneg i)
  apply (le_of_mul_le_mul_left · (show 0 < (i:ℤ)+2 by positivity))
  rw [←mul_assoc,cat_rule]
  exact b

theorem top_F (i : ℕ) : F (i+3) i=cat i := by
  have a := scalar_fan i i (by omega)
  have c := succ_mul_catalan_eq_centralBinom i
  apply mul_left_cancel₀ (show (i:ℤ)+1≠0 by positivity)
  simp only [add_sub_cancel_left,one_mul] at a
  rw [a]
  unfold binRow cat
  simpa [Nat.centralBinom,two_mul] using (show ((i:ℤ)+1)*(catalan i:ℤ)=(i.centralBinom:ℤ) by exact_mod_cast c).symm

theorem row_step (m t : ℕ) (h : t+1 ≤ m) :
    F (m+3) t=F (m+3) (t+1)-F (m+2) (t+1) := by
  have eq := congrArg (coeff (t+1)) (fan_step m)
  rw [sub_mul, one_mul,map_sub,coeff_succ_X_mul] at eq
  rw [coeff_fan (by omega) (by omega), coeff_fan (by omega) (by omega),
    coeff_fan (by omega) (by omega)] at eq
  omega

theorem dead {a t : ℕ} (h : a<t) : F (a+3) t=0 := by simp [F, show ¬a+3≤2 by omega, show ¬t≤a by omega]

theorem tail1 (i : ℕ) : F (i+4) i=cat (i+1) := by
  have e := row_step (i+1) i (by omega)
  rw [top_F (i+1), dead (a:=i) (by omega)] at e
  simpa using e

theorem tail2 (i : ℕ) : F (i+5) i=cat (i+2)-cat (i+1) := by
  have e := row_step (i+2) i (by omega)
  rw [tail1 (i+1),top_F (i+1)] at e
  exact e

theorem tail3 (i : ℕ) : F (i+6) i=cat (i+3)-2*cat (i+2) := by
  have e := row_step (i+3) i (by omega)
  rw [tail2 (i+1),tail1 (i+1)] at e
  linarith

end AssocTail
