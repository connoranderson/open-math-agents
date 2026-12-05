import Fan

namespace AssocShell

theorem positive_F (n k : ℕ) : 0 ≤ F n k := by
  unfold F
  split_ifs <;> positivity

theorem positive_P (n j k : ℕ) : 0 ≤ P n j k :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (positive_F _ _) (positive_F _ _))

theorem fan_cap {v k : ℕ} (_h : 2 ≤ v) (hk : v-2 < k) : F v k=0 := by
  unfold F
  split_ifs <;> omega

theorem pair_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-4 < k) :
    P n j k=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases small : i ≤ j-2
  · rw [fan_cap (v := n-j) (by omega) (by omega), mul_zero]
  · rw [fan_cap hj (by omega : j-2 < i), zero_mul]

theorem near_cap {n j k : ℕ} (hj : 2 ≤ j) (hr : j+2 ≤ n) (hk : n-2 < k) :
    N n j k=0 := by
  simp only [N, shift, if_pos (show 1 ≤ k by omega), if_pos (show 2 ≤ k by omega)]
  have kill {v u : ℕ} (hv : 3 ≤ v) (hu : v-3 < u) : F v u=0 := by
    simp [F, show ¬v ≤ 2 by omega, show ¬u ≤ v-3 by omega]
  rw [kill (by omega : 3≤n) (by omega), kill (by omega : 3≤n-1) (by omega : n-1-3<k),
    kill (by omega : 3≤n-1) (by omega : n-1-3<k-1),
    kill (by omega : 3≤n-1) (by omega : n-1-3<k-2),
    pair_cap hj hr (by omega : n-4<k-1), pair_cap hj hr (by omega : n-4<k-2)]
  norm_num

theorem pair_reflect (n j k : ℕ) (hj : j ≤ n) : P n j k = P n (n-j) k := by
  unfold P
  rw [show n-(n-j)=j by omega, ←Finset.sum_range_reflect (fun i => F j i * F (n-j) (k-i))]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel, show k-(k-i)=i by omega]
  ring

theorem near_reflect (n j k : ℕ) (hj : j ≤ n) : N n j k=N n (n-j) k := by
  unfold N
  rw [show P n j = P n (n-j) from funext (fun k => pair_reflect n j k hj)]

theorem F_zero (n : ℕ) : F n 0=1 := by
  by_cases h : n ≤ 2
  · simp [F,h]
  · have hdiv := Nat.div_self (show 0<n-2 by omega)
    simp only [F, h, if_false, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.sub_zero,
      Nat.add_zero, mul_one, hdiv, Nat.cast_one]

theorem F_one (n : ℕ) : F n 1=(n-3 : ℕ) := by
  by_cases h : 4 ≤ n
  · simp only [F, show ¬n≤2 by omega, if_false, show 1≤n-3 by omega, if_true,
      Nat.choose_one_right, show n-3+1=n-2 by omega, show n-2-1=n-3 by omega,
      Nat.mul_div_cancel _ (show 0<n-2 by omega)]
  · interval_cases n <;> decide

theorem P_zero (n j : ℕ) : P n j 0=1 := by simp [P,F_zero]

theorem N_zero {n j : ℕ} : N n j 0=1 := by simp [N, shift, F_zero]

theorem N_one {n j : ℕ} (hn : 4 ≤ n) : N n j 1=(n-3 : ℕ) := by
  simp [N, shift, F_zero,F_one,P_zero]
  omega

end AssocShell
