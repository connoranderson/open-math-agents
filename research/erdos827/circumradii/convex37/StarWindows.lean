import Mathlib

open Finset
namespace ConvexRainbow

/-- The sum of all k-step windows of a cyclic measure of mass π is kπ. -/
theorem cyclic_windows {n : ℕ} [NeZero n] (g : Fin n→ℝ) (k : ℕ)
    (total : ∑i,g i=Real.pi) :
    ∑i,∑j∈range k,g (i + (Fin.ofNat n j))=(k:ℝ)*Real.pi := by
  have same (j : ℕ) : ∑i,g (i+(Fin.ofNat n j))=Real.pi := by
    rw [←total]
    exact Fintype.sum_equiv (Equiv.addRight (Fin.ofNat n j)) _ _ (fun i=>rfl)
  rw [sum_comm]
  simp only [same,sum_const,card_range,nsmul_eq_mul]

/-- Removing the two endpoint windows over all observers costs 2kπ. A strict
unused angular contribution anywhere makes the integral pair count drop by one. -/
theorem angular_count {n k : ℕ} (hn : 2≤n) (e : Fin n→ℕ) (eligible : Fin n→ℝ)
    (total : (∑i,eligible i) + 2*(k:ℝ)*Real.pi = (n:ℝ)*k*Real.pi)
    (pair : ∀i,(e i:ℝ)*Real.pi≤eligible i)
    (slack : ∃i,(e i:ℝ)*Real.pi<eligible i) :
    (∑i,e i)≤(n-2)*k-1 := by
  obtain ⟨i,hi⟩:=slack
  have lt:=sum_lt_sum (s:=univ) (fun j _=>pair j) ⟨i,mem_univ _,hi⟩
  rw [←sum_mul,←Nat.cast_sum] at lt
  have h : (↑(∑i,e i):ℝ)<((n:ℝ)-2)*k := by
    apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
    nlinarith [lt,total]
  rw [←Nat.cast_ofNat (R:=ℝ) (n:=2),←Nat.cast_sub hn,←Nat.cast_mul] at h
  have := (Nat.cast_lt (α:=ℝ)).mp h
  omega

end ConvexRainbow
#print axioms ConvexRainbow.cyclic_windows
#print axioms ConvexRainbow.angular_count
