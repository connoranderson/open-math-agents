import Mathlib

open Finset
namespace LinearShell
noncomputable section
abbrev radius : ℝ := 1/128
abbrev delta : ℝ := 1/32
abbrev factor : ℝ := 32/31
abbrev growth : ℝ := 64*factor^3*radius

theorem geometric_cap {x : ℝ} (lo : 0≤x) (hi : x<1) (M : ℕ) :
    ∑i∈range M,x^i≤1/(1-x) := by
  apply (le_div_iff₀ (by linarith : 0<1-x)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg lo M]

theorem layer_majorant (j : ℕ) :
    (16:ℝ)^(j+1) * (2*4^(j+1)*radius^(j+2)) * factor^(3*(j+2)+1)=
    2*radius*factor^4*growth*growth^j := by
  have exp : 3*(j+2)+1=3*j+7 := by omega
  rw [exp,pow_add factor (3*j) 7,pow_mul factor 3 j]
  simp only [growth,mul_pow,pow_succ]
  rw [show (64:ℝ)=16*4 by norm_num,mul_pow]
  ring

theorem deletion_constant (M : ℕ) :
    radius*factor^4+∑j∈range M,
      (16:ℝ)^(j+1)*(2*4^(j+1)*radius^(j+2))*factor^(3*(j+2)+1)≤delta := by
  simp only [layer_majorant,←mul_sum]
  have h:=geometric_cap (by norm_num : 0≤growth) (by norm_num : growth<1) M
  have p:=mul_le_mul_of_nonneg_left h (by norm_num : 0≤2*radius*factor^4*growth)
  calc
    _ ≤ radius*factor^4+(2*radius*factor^4*growth)*(1/(1-growth)):=by linarith only [p]
    _ ≤ delta:=by norm_num

theorem higher_log_coefficient (j : ℕ) (lo : 2≤j) :
    ((j:ℝ)+1)*128^(j+1)/31≤512^j := by
  induction j,lo using Nat.le_induction with
  | base => norm_num
  | succ j ge ih =>
    have h : (j:ℝ)+2≤4*((j:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have q:=mul_le_mul_of_nonneg_right h (by positivity : 0≤(128:ℝ)^(j+1))
    push_cast
    rw [show j+1+1=(j+1)+1 by omega,pow_succ (128:ℝ),pow_succ (512:ℝ)]
    nlinarith only [ih,q]

end
end LinearShell
#print axioms LinearShell.deletion_constant
#print axioms LinearShell.higher_log_coefficient
