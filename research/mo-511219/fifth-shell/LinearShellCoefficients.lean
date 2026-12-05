import LinearShellRatios

namespace LinearShell

/-- The convolution of a coefficient sequence with a tail of the logarithmic derivative. -/
def convolution (b a : ℕ→ℝ) (m : ℕ) : ℕ→ℝ
  | 0 => b m*a 0
  | k+1 => b m*a (k+1) + convolution b a (m+1) k

noncomputable def reciprocal (a : ℕ→ℝ) : ℕ→ℝ
  | 0 => 0
  | k+1 => a k/a (k+1)

theorem convolution_eq {a b : ℕ→ℝ} (m k : ℕ) (pos : ∀i≤k,0<a i) :
    convolution b a m k=horner b (reciprocal a) m k*a k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [convolution,horner,add_mul,ih (m+1) (fun i hi=>pos i (by omega))]
    have nz:=(pos (k+1) le_rfl).ne'
    rw [reciprocal]
    field_simp

theorem reciprocal_rec {a b : ℕ→ℝ} {t : ℝ} {N : ℕ}
    (deriv : ∀k≤N,((k:ℝ)+1)*t*a (k+1)=convolution b a 0 k)
    {k : ℕ} (hk : k≤N) (pos : ∀i≤k+1,0<a i) :
    reciprocal a (k+1)*horner b (reciprocal a) 0 k=((k:ℝ)+1)*t := by
  have eq:=deriv k hk
  rw [convolution_eq 0 k (fun i hi=>pos i (by omega))] at eq
  rw [reciprocal]
  field_simp [(pos (k+1) le_rfl).ne']
  linarith only [eq]

theorem coefficient_positive_of_stability {a b : ℕ→ℝ} {t : ℝ} (ht : 0<t) (stable : RatioStability b)
    (one : b 0=1) (start : 0<a 0) {N : ℕ} (range : 16*(N:ℝ)*t≤1)
    (deriv : ∀k≤N,((k:ℝ)+1)*t*a (k+1)=convolution b a 0 k)
    (j : ℕ) (hj : j≤N+1) : 0<a j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact start
    | succ k =>
      have pos (i : ℕ) (hi : i≤k) : 0<a i := ih i (by omega) (by omega)
      have steps (i : ℕ) (hi : i<k) :
          |reciprocal a (i+1)-reciprocal a i|≤2*t := by
        have less : (i:ℝ)≤N:=by exact_mod_cast (by omega : i≤N)
        have cap : 16*(i:ℝ)*t≤1 := by nlinarith [mul_le_mul_of_nonneg_right less ht.le]
        have inc:=ratio_increase_of_stability (u:=reciprocal a) ht stable one rfl i
          (fun x hx=>reciprocal_rec deriv (by omega) (fun l hl=>pos l (by omega))) cap i le_rfl
        simpa only [abs_of_pos inc.1] using inc.2
      have bound (i : ℕ) (hi : i≤k) : |reciprocal a i|≤2*(i:ℝ)*t := by
        induction i with
        | zero => simp [reciprocal]
        | succ i prev =>
          have s:=steps i (by omega)
          have p:=prev (by omega)
          calc
            |reciprocal a (i+1)|=|(reciprocal a (i+1)-reciprocal a i)+reciprocal a i|:=by rw [sub_add_cancel]
            _≤_:=abs_add_le ..
            _≤2*((i+1:ℕ):ℝ)*t:=by push_cast;linarith
      have small (i : ℕ) (hi : i≤k) : |reciprocal a i|≤1/8 := by
        have h:=bound i hi
        have less : (i:ℝ)≤N:=by exact_mod_cast (by omega : i≤N)
        nlinarith [mul_le_mul_of_nonneg_right less ht.le]
      have h:=abs_le.mp (stable.near _ k small)
      have H : 0<horner b (reciprocal a) 0 k:=by linarith [h.1]
      have eq:=deriv k (by omega)
      rw [convolution_eq 0 k pos] at eq
      have p:=mul_pos H (pos k le_rfl)
      rw [←eq] at p
      exact pos_of_mul_pos_right p (by positivity)

theorem coefficient_strict_of_stability {a b : ℕ→ℝ} {t : ℝ} (ht : 0<t) (stable : RatioStability b)
    (one : b 0=1) (start : 0<a 0) {N : ℕ} (range : 16*(N:ℝ)*t≤1)
    (deriv : ∀k≤N,((k:ℝ)+1)*t*a (k+1)=convolution b a 0 k)
    (k : ℕ) (hk : 1≤k) (hi : k≤N) : a (k-1)*a (k+1)<(a k)^2 := by
  have pos:=coefficient_positive_of_stability ht stable one start range deriv
  have inc:=ratio_increase_of_stability (u:=reciprocal a) ht stable one rfl N
    (fun j hj=>reciprocal_rec deriv hj (fun i hi=>pos i (by omega))) range k hi
  cases k with
  | zero => omega
  | succ j =>
    have h : a j/a (j+1)<a (j+1)/a (j+2) := by
      simpa [reciprocal] using (sub_pos.mp inc.1)
    have cross:=(div_lt_div_iff₀ (pos (j+1) (by omega)) (pos (j+2) (by omega))).mp h
    simpa [pow_two] using cross

theorem coefficient_positive {a b : ℕ→ℝ} {t : ℝ} (ht : 0<t) (hb : ∀m,|b m|≤1)
    (one : b 0=1) (start : 0<a 0) {N : ℕ} (range : 16*(N:ℝ)*t≤1)
    (deriv : ∀k≤N,((k:ℝ)+1)*t*a (k+1)=convolution b a 0 k)
    (j : ℕ) (hj : j≤N+1) : 0<a j :=
  coefficient_positive_of_stability ht (stability_of_unit hb one) one start range deriv j hj

theorem coefficient_strict {a b : ℕ→ℝ} {t : ℝ} (ht : 0<t) (hb : ∀m,|b m|≤1)
    (one : b 0=1) (start : 0<a 0) {N : ℕ} (range : 16*(N:ℝ)*t≤1)
    (deriv : ∀k≤N,((k:ℝ)+1)*t*a (k+1)=convolution b a 0 k)
    (k : ℕ) (hk : 1≤k) (hi : k≤N) : a (k-1)*a (k+1)<(a k)^2 :=
  coefficient_strict_of_stability ht (stability_of_unit hb one) one start range deriv k hk hi

end LinearShell
#print axioms LinearShell.coefficient_strict
