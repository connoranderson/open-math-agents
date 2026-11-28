import SphereTail
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Erdos142Nroot
open Finset Polynomial Erdos142Sphere

/-- Evaluation of the charge generating polynomial at an integer base. -/
def sphereCode (b : ℕ) : List ℕ → ℕ
  | [] => 1
  | q::qs => (∑ x ∈ range q, b^(charge q x)) * sphereCode b qs

private noncomputable def generating : List ℕ → ℕ[X]
  | [] => 1
  | q::qs => (∑ x ∈ range q, X^(charge q x)) * generating qs

private theorem code_eq (b : ℕ) (qs : List ℕ) : (generating qs).eval b = sphereCode b qs := by
  induction qs with
  | nil => simp [sphereCode,generating]
  | cons q qs ih => simp only [generating,sphereCode,eval_mul,eval_finsetSum,eval_pow,eval_X,ih]

private theorem code_one (qs : List ℕ) : sphereCode 1 qs = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [sphereCode,ih]

private theorem gen_coeff (qs : List ℕ) (E e : ℕ) (he : e<E+1) :
    (generating qs).coeff e = (row qs E)[e] := by
  induction qs generalizing e with
  | nil => simp only [generating,row,Vector.getElem_ofFn,coeff_one]
  | cons q qs ih =>
    simp only [generating,Finset.sum_mul,finsetSum_coeff,coeff_X_pow_mul',row,Vector.getElem_ofFn]
    apply sum_congr rfl
    intro x hx
    split_ifs with h
    · exact ih _ (by omega)
    · rfl

private theorem base_digit_eq_coeff (p : ℕ[X]) (b : ℕ) (h : p.eval 1 < b) (e : ℕ) :
    (p.eval b / b^e) % b = p.coeff e := by
  have decomp (p : ℕ[X]) (s : ℕ) : (p.divX).eval s*s+p.coeff 0 = p.eval s := by
    simpa only [eval_add,eval_mul,eval_X,eval_C] using congrArg (Polynomial.eval s) (divX_mul_X_add p)
  induction e generalizing p with
  | zero =>
    have at_one := decomp p 1
    rw [mul_one] at at_one
    simp only [pow_zero,Nat.div_one]
    rw [← decomp p b, Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  | succ e ih =>
    have at_one := decomp p 1
    rw [mul_one] at at_one
    have hb : 0 < b := by omega
    have hc : p.coeff 0 < b := by omega
    rw [pow_succ',← Nat.div_div_eq_div_mul, ← decomp p b, Nat.mul_comm (p.divX.eval b) b,
      Nat.mul_add_div hb,Nat.div_eq_of_lt hc,add_zero, ←coeff_divX]
    exact ih _ (by omega)

theorem packed_full (qs : List ℕ) (e k w b : ℕ)
    (he : qs.all (fun q => decide (Even q)) = true)
    (hb : qs.prod < b) (hk : (sphereCode b qs / b^e) % b = k)
    (hw : (radix qs-1)/2 ≤ w) : Pack k w := by
  apply full_pack qs e k w he _ hw
  rw [←gen_coeff qs e e (by omega),←hk,←code_eq]
  symm
  apply base_digit_eq_coeff
  rwa [code_eq,code_one]
end Erdos142Nroot
#print axioms Erdos142Nroot.packed_full
