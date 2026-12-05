import Mathlib

namespace AssocShell

def F (v k : ℕ) : ℤ :=
  if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
    (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0

def shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0

def P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)

def N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k

private theorem ballot_dvd (m k : ℕ) : m+1 ∣ (m+1-k) * (m+k).choose k := by
  rw [Nat.sub_mul]
  apply Nat.dvd_sub
  · exact dvd_mul_right _ _
  · cases k with
    | zero => simp
    | succ t =>
      rw [mul_comm, Nat.choose_succ_right_eq, show m+(t+1)-t = m+1 by omega]
      exact dvd_mul_left _ _

theorem uncancel (m k : ℕ) (hk : k ≤ m) :
    ((m+1 : ℕ) : ℤ) * F (m+3) k = ((m+1-k : ℕ) : ℤ) * ((m+k).choose k : ℤ) := by
  simp only [F, show ¬ m+3 ≤ 2 by omega, if_false,
    show m+3-3 = m by omega, hk, if_true, show m+3-2 = m+1 by omega]
  exact_mod_cast (mul_comm _ _).trans (Nat.div_mul_cancel (ballot_dvd m k))

private theorem choose_log (m t : ℕ) :
    (m+t).choose t * (m+(t+2)).choose (t+2) ≤ ((m+(t+1)).choose (t+1))^2 := by
  let a := (m+t).choose t
  let b := (m+(t+1)).choose (t+1)
  let c := (m+(t+2)).choose (t+2)
  change a*c ≤ b^2
  have ab : (m+t+1)*a = b*(t+1) := Nat.add_one_mul_choose_eq (m+t) t
  have bc : (m+t+2)*b = c*(t+2) := Nat.add_one_mul_choose_eq (m+(t+1)) (t+1)
  have h : (t+1)*(m+t+2) ≤ (t+2)*(m+t+1) := by nlinarith
  apply (Nat.le_of_mul_le_mul_left · (show 0 < (t+1)*(t+2) by positivity))
  calc
    (t+1)*(t+2)*(a*c) = (t+1)*a*(c*(t+2)) := by ring
    _ = (t+1)*(m+t+2)*(a*b) := by rw [←bc]; ring
    _ ≤ (t+2)*(m+t+1)*(a*b) := Nat.mul_le_mul_right _ h
    _ = (t+2)*b*((m+t+1)*a) := by ring
    _ = (t+1)*(t+2)*b^2 := by rw [ab]; ring

theorem fan_log (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) :
    F n (k-1) * F n (k+1) ≤ F n k ^ 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3, by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases h : t+2 ≤ m
  · have ua := uncancel m t (by omega)
    have ub := uncancel m (t+1) (by omega)
    have uc := uncancel m (t+2) h
    have hc : ((m+t).choose t : ℤ)*((m+(t+2)).choose (t+2) : ℤ) ≤
        ((m+(t+1)).choose (t+1) : ℤ)^2 := by exact_mod_cast choose_log m t
    have hw : ((m+1-t : ℕ) : ℤ)*((m+1-(t+2) : ℕ) : ℤ) ≤
        ((m+1-(t+1) : ℕ) : ℤ)^2 := by
      rw [Nat.cast_sub (show t ≤ m+1 by omega),
        Nat.cast_sub (show t+2 ≤ m+1 by omega), Nat.cast_sub (show t+1 ≤ m+1 by omega)]
      push_cast
      nlinarith
    apply (le_of_mul_le_mul_left · (show 0 < ((m+1 : ℕ) : ℤ)^2 by positivity))
    calc
      ((m+1 : ℕ) : ℤ)^2 * (F (m+3) t * F (m+3) (t+2)) =
        (((m+1 : ℕ) : ℤ)*F (m+3) t)*(((m+1 : ℕ) : ℤ)*F (m+3) (t+2)) := by ring
      _ = _ := by rw [ua, uc]; exact mul_mul_mul_comm _ _ _ _
      _ ≤ _ := mul_le_mul hw hc (by positivity) (by positivity)
      _ = (((m+1 : ℕ) : ℤ)*F (m+3) (t+1))^2 := by rw [ub, mul_pow]
      _ = _ := mul_pow _ _ _
  · have z : F (m+3) (t+2)=0 := by simp [F, show ¬ m+3≤2 by omega, h]
    rw [show t+1+1=t+2 by omega,z,mul_zero]
    positivity

end AssocShell
