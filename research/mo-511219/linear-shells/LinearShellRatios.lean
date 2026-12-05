import Mathlib

/-! A bounded logarithmic derivative forces strict log-concavity of the initial
coefficients of a polynomial. The proof controls successive reciprocal ratios
using a nested sum, so the error estimate does not grow with the index. -/
namespace LinearShell

def horner (b u : ℕ→ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => b m
  | k+1 => b m + u (k+1)*horner b u (m+1) k

theorem horner_bound {b u : ℕ→ℝ} (hb : ∀m, |b m|≤1) (m k : ℕ)
    (small : ∀i≤k, |u i|≤1/8) : |horner b u m k|≤8/7 := by
  induction k generalizing m with
  | zero => simpa [horner] using (hb m).trans (by norm_num : (1:ℝ)≤8/7)
  | succ k ih =>
    rw [horner]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have mul:=mul_le_mul (small (k+1) le_rfl) (ih (m+1) (fun i hi=>small i (by omega)))
      (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
    linarith [hb m]

theorem horner_near {b u : ℕ→ℝ} (hb : ∀m, |b m|≤1) (one : b 0=1) (k : ℕ)
    (small : ∀i≤k, |u i|≤1/8) : |horner b u 0 k-1|≤1/7 := by
  cases k with
  | zero => norm_num [horner,one]
  | succ k =>
    rw [horner,one,add_sub_cancel_left,abs_mul]
    have mul:=mul_le_mul (small (k+1) le_rfl)
      (horner_bound hb 1 k (fun i hi=>small i (by omega)))
      (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
    linarith

theorem horner_change {b u : ℕ→ℝ} {t : ℝ} (ht : 0<t) (hb : ∀m, |b m|≤1)
    (zero : u 0=0) (m k : ℕ) (small : ∀i≤k+1, |u i|≤1/8)
    (step : ∀i≤k, |u (i+1)-u i|≤2*t) :
    |horner b u m (k+1)-horner b u m k|≤3*t := by
  induction k generalizing m with
  | zero =>
    have s:=step 0 le_rfl
    simp only [zero,sub_zero] at s
    simp only [horner,add_sub_cancel_left,abs_mul]
    have h:=mul_le_mul s (hb (m+1)) (abs_nonneg _) (by positivity : 0≤2*t)
    linarith
  | succ k ih =>
    let v:=horner b u (m+1) (k+1)
    let w:=horner b u (m+1) k
    have vb : |v|≤8/7:=horner_bound hb _ _ (fun i hi=>small i (by omega))
    have dw : |v-w|≤3*t:=ih (m+1) (fun i hi=>small i (by omega))
      (fun i hi=>step i (by omega))
    have ds:=step (k+1) le_rfl
    have eq : horner b u m (k+1+1)-horner b u m (k+1)=
        (u (k+1+1)-u (k+1))*v + u (k+1)*(v-w) := by
      change (b m+u (k+1+1)*v)-(b m+u (k+1)*w)=_
      ring
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have h₁:=mul_le_mul ds vb (abs_nonneg _) (by positivity : 0≤2*t)
    have h₂:=mul_le_mul (small (k+1) (by omega)) dw (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
    linarith

/-- The two estimates on the nested coefficient sums needed for strict log-concavity. -/
structure RatioStability (b : ℕ→ℝ) : Prop where
  near : ∀ (u : ℕ→ℝ) (k : ℕ), (∀i≤k, |u i|≤1/8) → |horner b u 0 k-1|≤1/7
  variation : ∀ (u : ℕ→ℝ) (t : ℝ), 0<t → u 0=0 → ∀ k,
    (∀i≤k+1, |u i|≤1/8) → (∀i≤k, |u (i+1)-u i|≤2*t) →
    |horner b u 0 (k+1)-horner b u 0 k|≤5*t

theorem stability_of_unit {b : ℕ→ℝ} (hb : ∀m, |b m|≤1) (one : b 0=1) : RatioStability b where
  near u k := horner_near hb one k
  variation u t ht zero k small step :=
    (horner_change ht hb zero 0 k small step).trans (by linarith)

theorem ratio_increase_of_stability {b u : ℕ→ℝ} {t : ℝ} (ht : 0<t) (stable : RatioStability b)
    (one : b 0=1) (zero : u 0=0) (N : ℕ)
    (rec : ∀k≤N,u (k+1)*horner b u 0 k=((k:ℝ)+1)*t)
    (range : 16*(N:ℝ)*t≤1) (k : ℕ) (hk : k≤N) :
    0<u (k+1)-u k ∧ u (k+1)-u k≤2*t := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have steps (i : ℕ) (hi : i<k) : |u (i+1)-u i|≤2*t := by
      obtain ⟨pos,lim⟩:=ih i hi (by omega)
      rwa [abs_of_pos pos]
    have hist_bound (i : ℕ) (hi : i≤k) : |u i|≤2*(i:ℝ)*t := by
      induction i with
      | zero => simp [zero]
      | succ i sub =>
        have prev:=sub (by omega)
        have inc:=steps i (by omega)
        calc
          |u (i+1)|=|(u (i+1)-u i)+u i|:=by rw [sub_add_cancel]
          _ ≤ |u (i+1)-u i|+|u i|:=abs_add_le ..
          _ ≤ 2*((i+1:ℕ):ℝ)*t:=by push_cast;linarith
    have small (i : ℕ) (hi : i≤k) : |u i|≤1/8 := by
      have bnd:=hist_bound i hi
      have ord : (i:ℝ)≤N := by exact_mod_cast hi.trans hk
      nlinarith [mul_le_mul_of_nonneg_right ord ht.le]
    have atK := rec k hk
    cases k with
    | zero =>
      simp only [horner,one,mul_one,Nat.cast_zero,zero_add,one_mul] at atK
      rw [zero,sub_zero,atK]
      exact ⟨ht,by linarith⟩
    | succ k =>
      have before:=rec k (by omega)
      have near:=abs_le.mp (stable.near u (k+1) small)
      have variation:=stable.variation u t ht zero k small (fun i hi=>steps i (by omega))
      have err:=mul_le_mul (small (k+1) le_rfl) variation (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
      rw [←abs_mul] at err
      have errB:=abs_le.mp err
      let H:=horner b u 0 (k+1)
      let H₀:=horner b u 0 k
      have hl : 6/7≤H := by dsimp [H];linarith [near.1]
      have hz : 0<H := by linarith
      have eq : (u (k+2)-u (k+1))*H=t-u (k+1)*(H-H₀) := by
        dsimp [H,H₀];push_cast at atK;nlinarith only [atK,before]
      have pos : 0<(u (k+2)-u (k+1))*H := by
        rw [eq]; dsimp [H,H₀];linarith [errB.2]
      refine ⟨pos_of_mul_pos_left pos hz.le,?_⟩
      apply (le_of_mul_le_mul_right · hz)
      rw [eq]
      have mono:=mul_le_mul_of_nonneg_left hl (by positivity : 0≤2*t)
      dsimp [H,H₀] at *
      linarith [errB.1]

theorem ratio_increase {b u : ℕ→ℝ} {t : ℝ} (ht : 0<t) (hb : ∀m, |b m|≤1)
    (one : b 0=1) (zero : u 0=0) (N : ℕ)
    (rec : ∀k≤N,u (k+1)*horner b u 0 k=((k:ℝ)+1)*t)
    (range : 16*(N:ℝ)*t≤1) (k : ℕ) (hk : k≤N) :
    0<u (k+1)-u k ∧ u (k+1)-u k≤2*t :=
  ratio_increase_of_stability ht (stability_of_unit hb one) one zero N rec range k hk

end LinearShell
#print axioms LinearShell.ratio_increase
