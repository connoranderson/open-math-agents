import HarmonicGain
import Mathlib.NumberTheory.Primorial

namespace Erdos101Quartic
open Finset

/-- A cutoff of size log₄(n/8) fits the primorial into the grid and retains the
full coefficient of log log n, up to the explicit additive error log 4. -/
theorem explicit_loglog_gain (n : ℕ) (hn : 128 ≤ n) :
    ∃ y : ℕ, 2 ≤ y ∧ 8*(∏ p ∈ oddPrimesThrough y,p) ≤ n ∧
      Real.log (Real.log (n:ℝ))-Real.log 4 ≤
        3*(∏ p ∈ oddPrimesThrough y, (1+(p:ℝ)⁻¹)) := by
  let y := Nat.log 4 (n/8)
  have hy : 2 ≤ y := Nat.le_log_of_pow_le (by decide : 1 < 4) (by omega)
  have hprev : 4^y ≤ n/8 := Nat.pow_log_le_self 4 (by omega)
  have hnext : n/8 < 4^(y+1) := Nat.lt_pow_succ_log_self (by decide : 1<4) _
  have hW : (∏ p∈oddPrimesThrough y,p) ≤ primorial y := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    · intro p hp _
      exact (mem_filter.mp hp).2.pos
  refine ⟨y,hy,?_,?_⟩
  · have := hW.trans ((primorial_le_four_pow y).trans hprev)
    omega
  have nle : n ≤ 4^(y+3) := by
    have q : 4^(y+3) = 4^(y+1)*16 := by ring
    omega
  have hlog4 : Real.log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlogpos : 0 < Real.log (n:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hln : Real.log (n:ℝ) ≤ 4*((y:ℝ)+1) := by
    calc
      _ ≤ Real.log ((4:ℝ)^(y+3)) := Real.log_le_log (by positivity) (by exact_mod_cast nle)
      _ = ((y:ℝ)+3)*Real.log 4 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ ((y:ℝ)+3)*2 := by gcongr
      _ ≤ _ := by
        have hyr : (2:ℝ)≤y := by exact_mod_cast hy
        linarith
  have hll := Real.log_le_log hlogpos hln
  rw [Real.log_mul (by norm_num) (by positivity)] at hll
  have hh := log_add_one_le_harmonic y
  push_cast at hh
  linarith [harmonic_prime_gain y hy]

end Erdos101Quartic
#print axioms Erdos101Quartic.explicit_loglog_gain
