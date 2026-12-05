import Mathlib

open Finset
namespace HullWindows

/-- The sum of all cyclic windows, allowing every starting vertex once. -/
theorem cyclic_sum {h k : ℕ} [NeZero h] (a : Fin h → ℝ) :
    (∑ i : Fin h, ∑ j ∈ range k,a (i+(Fin.ofNat h j))) = (k:ℝ)*∑ i,a i := by
  rw [sum_comm]
  calc _ = ∑ _j ∈ range k,∑i,a i := by
              apply sum_congr rfl
              intro j _
              exact Equiv.sum_comp (Equiv.addRight (Fin.ofNat h j)) a
       _ = _ := by simp [nsmul_eq_mul]

/-- An interior observer in a convex polygon can be charged on fewer than
four times the window length, since each charged window subtends over 90 degrees. -/
theorem interior_bound {h k : ℕ} [NeZero h] (hk : 0 < k) (a : Fin h → ℝ)
    (ha : ∀i,0≤a i) (full : ∑i,a i = 2*Real.pi) :
    #((univ : Finset (Fin h)).filter (fun i => Real.pi/2 < ∑ j ∈ range k, a (i+(Fin.ofNat h j)))) < 4*k := by
  let S := (univ : Finset (Fin h)).filter (fun i => Real.pi/2 < ∑ j ∈ range k, a (i+(Fin.ofNat h j)))
  change S.card < _
  by_cases emp : S.Nonempty
  · have L : ((S.card:ℝ)*(Real.pi/2)) < ∑i∈S,∑j ∈ range k,a (i+(Fin.ofNat h j)) := by
      calc _ = ∑ _i∈S,Real.pi/2 := by simp [nsmul_eq_mul]
           _ < _ := sum_lt_sum_of_nonempty emp (fun i hi => (mem_filter.mp hi).2)
    have U : (∑i∈S,∑j ∈ range k,a (i+(Fin.ofNat h j))) ≤ ∑i : Fin h,∑j∈range k,a (i+(Fin.ofNat h j)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sum_nonneg fun j _ => ha _)
    rw [cyclic_sum,full] at U
    by_contra! ge
    have ge' : 4*(k:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast ge
    nlinarith [mul_le_mul_of_nonneg_right ge' Real.pi_pos.le]
  · simp [not_nonempty_iff_eq_empty.mp emp,hk]

/-- Positive angular windows in a linear arc of total size at most two right
angles have intersecting supports. -/
theorem linear_overlap {M k p q : ℕ} (a : ℕ → ℝ) (ha : ∀i,0≤a i)
    (tot : ∑ i ∈ range M,a i ≤ Real.pi) (pM : p+k≤M) (qM : q+k≤M)
    (pwide : Real.pi/2 < ∑ i ∈ Ico p (p+k),a i)
    (qwide : Real.pi/2 < ∑ i ∈ Ico q (q+k),a i) : q < p+k := by
  by_contra! h
  have dj : Disjoint (Ico p (p+k)) (Ico q (q+k)) := by
    apply disjoint_left.mpr
    intro i ip iq
    have hp := (mem_Ico.mp ip).2
    have hq := (mem_Ico.mp iq).1
    omega
  have sub : Ico p (p+k) ∪ Ico q (q+k) ⊆ range M := by
    intro i hi
    rcases mem_union.mp hi with hi|hi <;> have := (mem_Ico.mp hi).2 <;> apply mem_range.mpr <;> omega
  have le := sum_le_sum_of_subset_of_nonneg (f:=a) sub (fun i _ _ => ha i)
  rw [sum_union dj] at le
  linarith

theorem hull_bound {M k : ℕ} (a : ℕ → ℝ) (ha : ∀i,0≤a i)
    (tot : ∑ i ∈ range M,a i ≤ Real.pi) (S : Finset ℕ)
    (bound : ∀i∈S, i+k ≤ M ∧ Real.pi/2 < ∑j∈Ico i (i+k),a j) :
    S.card ≤ k := by
  by_cases h : S.Nonempty
  · let p := S.min' h
    have pm := S.min'_mem h
    have pwide := bound p pm
    have sub : S⊆Ico p (p+k) := by
      intro i hi
      exact mem_Ico.mpr ⟨S.min'_le i hi,linear_overlap a ha tot pwide.1 (bound i hi).1 pwide.2 (bound i hi).2⟩
    simpa using card_le_card sub
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- At a diametral endpoint, the other endpoint must be strictly internal
to a charged angular window. There are at most k-1 such windows. -/
theorem diameter_bound {k b : ℕ} (S : Finset ℕ) (crosses : ∀i∈S,i < b ∧ b < i+k) :
    S.card ≤ k-1 := by
  have sub : S ⊆ Ico ((b+1)-k) b := by
    intro i hi
    obtain ⟨h₁,h₂⟩:=crosses i hi
    exact mem_Ico.mpr ⟨by omega,h₁⟩
  have e:=card_le_card sub
  rw [Nat.card_Ico] at e
  omega

end HullWindows
#print axioms HullWindows.interior_bound
#print axioms HullWindows.hull_bound
#print axioms HullWindows.diameter_bound
