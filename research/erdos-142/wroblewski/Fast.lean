import Checks
namespace Erdos142Nroot

/-- The two representatives of a natural number below twice the modulus. -/
private theorem mod_cases {x m : ℕ} (hx : x < 2*m) :
    x = x%m ∨ x = x%m+m := by
  by_cases h : x < m
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega : x ≥ m), Nat.mod_eq_of_lt (by omega : x-m < m)]
    omega

/-- Reflect the digit mask in each possible lift of 2b modulo m. Equality with
one bit certifies that the sole pair whose midpoint is b is (b,b). -/
theorem modular_mask (A : List ℕ) (m mask rev : ℕ)
    (hh : A.all (fun x => decide (x < m)) = true)
    (hm : covers A mask = true)
    (hr : A.all (fun x => rev.testBit (m-x) && rev.testBit (2*m-x) && rev.testBit (3*m-x)) = true)
    (hc : A.all (fun b => decide (mask &&& (rev >>> (2*m-b-b)) = 2^b)) = true) :
    Modular m A.toFinset := by
  intro a ha b hb c hC eq
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have hc' := List.mem_toFinset.mp hC
  have hh' {x : ℕ} (hx : x∈A) : x<m := of_decide_eq_true (List.all_eq_true.mp hh x hx)
  have ha₀ := hh' ha'
  have hb₀ := hh' hb'
  have hc₀ := hh' hc'
  have revc := List.all_eq_true.mp hr c hc'
  simp only [Bool.and_eq_true] at revc
  have getBit : rev.testBit (2*m-b-b+a) = true := by
    rcases mod_cases (by omega : a+c<2*m) with s|s <;>
      rcases mod_cases (by omega : b+b<2*m) with t|t
    · simpa only [show 2*m-b-b+a = 2*m-c by omega] using revc.1.2
    · simpa only [show 2*m-b-b+a = m-c by omega] using revc.1.1
    · simpa only [show 2*m-b-b+a = 3*m-c by omega] using revc.2
    · simpa only [show 2*m-b-b+a = 2*m-c by omega] using revc.1.2
  have hmatch := congrArg (fun z : ℕ => z.testBit a) (of_decide_eq_true (List.all_eq_true.mp hc b hb'))
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow,
    List.all_eq_true.mp hm a ha', getBit, Bool.and_self] at hmatch
  exact (of_decide_eq_true hmatch.symm).symm

end Erdos142Nroot
#print axioms Erdos142Nroot.modular_mask
