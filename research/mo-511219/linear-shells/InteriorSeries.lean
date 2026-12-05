import Fan

open PowerSeries
open AssocShell
namespace AssocInterior

def binRow (m k : ℕ) : ℤ := (m+k).choose k
noncomputable def invSeries (d : ℕ) : PowerSeries ℤ := (invOneSubPow ℤ d).val
noncomputable def fs (v : ℕ) : PowerSeries ℤ := (1-2*X)*invSeries (v-1)

theorem coeff_inv (m k : ℕ) : coeff k (invSeries (m+1)) = binRow m k := by
  simp [invSeries, invOneSubPow_val_succ_eq_mk_add_choose, binRow]
  exact Nat.choose_symm_add

theorem inv_peel (r : ℕ) : (1-X)*invSeries (r+1) = invSeries r := by
  simpa [invSeries] using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ r 1

theorem coeff_shift (s : PowerSeries ℤ) (i k : ℕ) :
    coeff k (X^i*s)=shift (fun d => coeff d s) i k := coeff_X_pow_mul' s i k

theorem scalar_fan (m k : ℕ) (hk : k ≤ m+1) :
    ((m:ℤ)+1)*F (m+3) k = ((m:ℤ)+1-k)*binRow m k := by
  by_cases h : k ≤ m
  · simpa [Nat.cast_sub (show k ≤ m+1 by omega), binRow] using uncancel m k h
  · have eq : k=m+1 := by omega
    subst k
    simp [F, show ¬m+3≤2 by omega]

theorem coeff_fan {v k : ℕ} (hv : 3 ≤ v) (hk : k ≤ v-2) : coeff k (fs v)=F v k := by
  obtain ⟨m,rfl⟩ : ∃ m,v=m+3 := ⟨v-3,by omega⟩
  have f : fs (m+3) = invSeries (m+1) - X*invSeries ((m+1)+1) := by
    change (1-2*X)*invSeries ((m+1)+1)=_
    rw [←inv_peel (m+1)]
    ring
  rw [f, map_sub, coeff_inv]
  cases k with
  | zero =>
    have u := scalar_fan m 0 (by omega)
    simp [binRow] at u ⊢
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    simpa using u.symm
  | succ t =>
    rw [coeff_succ_X_mul,coeff_inv]
    have h := scalar_fan m (t+1) (by omega)
    have raw := Nat.choose_succ_right_eq (m+(t+1)) t
    rw [show m+(t+1)-t=m+1 by omega] at raw
    have c : binRow m (t+1) * ((t:ℤ)+1) = binRow (m+1) t * ((m:ℤ)+1) := by
      simp only [binRow, show m+1+t=m+(t+1) by omega]
      exact_mod_cast raw
    push_cast at h
    apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by positivity)
    linear_combination -h + c

theorem coeff_pair {n j s : ℕ} (hl : 3 ≤ j) (hr : j+3 ≤ n)
    (hj : s ≤ j-2) (hj' : s ≤ n-j-2) :
    coeff s (fs j*fs (n-j))=P n j s := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold P
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [coeff_fan hl (by omega),coeff_fan (v := n-j) (by omega) (by omega)]

theorem fan_step (m : ℕ) : fs (m+2)=(1-X)*fs (m+3) := by
  unfold fs
  rw [show m+2-1=m+1 by omega,show m+3-1=(m+1)+1 by omega, ←inv_peel (m+1)]
  ring

theorem product_fs {m j : ℕ} (hj : 1 ≤ j) (hr : j+1 ≤ m+3) :
    fs j * fs (m+3-j)=(1-2*X)^2*invSeries (m+1) := by
  unfold fs
  have h : invSeries (m+1)=invSeries (j-1)*invSeries (m+3-j-1) := by
    unfold invSeries
    rw [←Units.val_mul, ←invOneSubPow_add, show j-1+(m+3-j-1)=m+1 by omega]
  rw [h]
  ring

theorem closed {m j s : ℕ} (hs : 2 ≤ s) (hl : s+1 ≤ j) (hr : j+s+1 ≤ m+3) :
    N (m+3) j s = F (m+3) s + shift (binRow m) 2 s -
      4*shift (binRow m) 3 s +4*shift (binRow m) 4 s := by
  let a := fs (m+3)
  let b := fs (m+2)
  let c := fs j*fs (m+3-j)
  have ca : ∀ u ≤ s, coeff u a=F (m+3) u :=
    fun u hu => coeff_fan (by omega) (by omega)
  have cb : ∀ u ≤ s, coeff u b=F (m+2) u :=
    fun u hu => coeff_fan (by omega) (by omega)
  have cc : ∀ u < s, coeff u c=P (m+3) j u :=
    fun u hu => coeff_pair (by omega) (by omega) (by omega) (by omega)
  have x1 (y : PowerSeries ℤ) : coeff s (X*y)=coeff (s-1) y := by
    simpa [shift, show 1 ≤ s by omega] using coeff_shift y 1 s
  have x2 (y : PowerSeries ℤ) : coeff s (X^2*y)=coeff (s-2) y := by
    simpa [shift,hs] using coeff_shift y 2 s
  let y := X*a+b+X*b-(X^2*b+X^2*b)-X*c+X^2*c
  have cy : coeff s y = N (m+3) j s := by
    simp only [y, map_add,map_sub,x1,x2,N,shift,if_pos (show 1 ≤ s by omega),if_pos hs,
      show m+3-1=m+2 by omega, ca (s-1) (by omega), cb s le_rfl, cb (s-1) (by omega), cb (s-2) (by omega),
      cc (s-1) (by omega), cc (s-2) (by omega), two_mul]
  have ba : b=(1-X)*a := fan_step m
  have cb' : c=(1-2*X)*b := by
    rw [show c=(1-2*X)^2*invSeries (m+1) from product_fs (by omega) (by omega)]
    change _ = (1-2*X)*((1-2*X)*invSeries (m+1))
    ring
  have yy : y=a+X^2*c := by dsimp only [y]; rw [cb',ba]; ring
  have expandX : X^2*c = X^2*invSeries (m+1) -
      ((X^3*invSeries (m+1) + X^3*invSeries (m+1))+
       (X^3*invSeries (m+1) + X^3*invSeries (m+1))) +
      ((X^4*invSeries (m+1) + X^4*invSeries (m+1))+
       (X^4*invSeries (m+1) + X^4*invSeries (m+1))) := by
    rw [show c=(1-2*X)^2*invSeries (m+1) from product_fs (by omega) (by omega)]
    ring
  rw [←cy,yy,expandX]
  simp only [map_add,map_sub,ca _ le_rfl,coeff_shift,coeff_inv]
  ring

end AssocInterior
