import Mathlib

/-! # Bounding the period contributed by a character orbit -/

namespace PolytopeCount.AffinePeriod
open Function

variable {A : Type*} [AddCommGroup A]

def shift (f : A ≃+ A) (a x : A) : A := f x + a

def orbitSum (f : A ≃+ A) (a : A) (n : ℕ) : A := ∑ i ∈ Finset.range n, f^[i] a

theorem iterate_additive (f : A ≃+ A) (n : ℕ) (x y : A) :
    f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem iterate_shift (f : A ≃+ A) (a : A) (n : ℕ) (x : A) :
    (shift f a)^[n] x = f^[n] x + orbitSum f a n := by
  induction n generalizing x with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [iterate_succ_apply, ih, shift, iterate_additive, iterate_succ_apply]
    simp only [orbitSum, Finset.sum_range_succ]
    abel

theorem blocks (f : A ≃+ A) (a : A) {s : ℕ} (hs : IsPeriodicPt f s a) (k : ℕ) :
    orbitSum f a (s*k) = k • orbitSum f a s := by
  induction k with
  | zero => simp [orbitSum]
  | succ k ih =>
    rw [Nat.mul_succ, orbitSum, Finset.sum_range_add, ← orbitSum, ih, succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm, iterate_add_apply, (hs.mul_const k).eq]

theorem orbit_period_bound [Fintype A] (f : A ≃+ A) (a : A) :
    minimalPeriod f a * addOrderOf (orbitSum f a (minimalPeriod f a)) ≤ Fintype.card A := by
  let F := shift f a
  let t := minimalPeriod F 0
  let s := minimalPeriod f a
  have hinj : Injective F := fun x y h => f.injective (add_right_cancel h)
  have ht : 0 < t := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts 0)
  have hzero : IsPeriodicPt F t 0 := isPeriodicPt_minimalPeriod _ _
  have fzero (n : ℕ) : f^[n] (0 : A) = 0 := (show IsFixedPt f (0 : A) from f.map_zero).iterate n
  have hsum : orbitSum f a t = 0 := by
    have h := hzero.eq
    change (shift f a)^[t] 0 = 0 at h
    simpa only [iterate_shift, fzero, zero_add] using h
  have hs : s ∣ t := by
    apply IsPeriodicPt.minimalPeriod_dvd
    have h := hzero.apply.eq
    have hFa : F 0 = a := by simp [F, shift]
    rw [hFa] at h
    change (shift f a)^[t] a = a at h
    change f^[t] a = a
    simpa only [iterate_shift, hsum, add_zero] using h
  obtain ⟨k,hk⟩ := hs
  have hord : addOrderOf (orbitSum f a s) ∣ k := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [hk, blocks _ _ (isPeriodicPt_minimalPeriod f a)] at hsum
    exact hsum
  have hd : s * addOrderOf (orbitSum f a s) ∣ t := hk ▸ Nat.mul_dvd_mul_left s hord
  exact (Nat.le_of_dvd ht hd).trans minimalPeriod_le_card

end PolytopeCount.AffinePeriod

#print axioms PolytopeCount.AffinePeriod.orbit_period_bound
