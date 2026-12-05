import LinearShellRatios

/-! The first correction in the logarithmic derivative of a polygon shell polynomial
is much smaller than the uniform bound on later terms. Keeping it improves the linear range. -/
namespace LinearShell

theorem horner_scale (z : ℝ) (b u : ℕ→ℝ) (m k : ℕ) :
    horner (fun j=>z*b j) u m k=z*horner b u m k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => rw [horner,ih,horner];ring

theorem stability_of_six {b : ℕ→ℝ} (hb : ∀m, |b m|≤6) (one : b 0=1) (low : |b 1|≤1/8) :
    RatioStability b := by
  let b' (m : ℕ) := (1/6:ℝ)*b m
  have std (m : ℕ) : |b' m|≤1 := by
    dsimp [b'];rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/6)];linarith [hb m]
  have big (u : ℕ→ℝ) (m k : ℕ) (small : ∀i≤k, |u i|≤1/8) :
      |horner b u m k|≤48/7 := by
    have h:=horner_bound (b:=b') std m k small
    rw [show horner b' u m k=(1/6:ℝ)*horner b u m k from horner_scale _ b u m k,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/6)] at h
    linarith
  have head_bound (u : ℕ→ℝ) (k : ℕ) (small : ∀i≤k, |u i|≤1/8) :
      |horner b u 1 k|≤1 := by
    cases k with
    | zero => exact low.trans (by norm_num)
    | succ k =>
      rw [horner]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      have z:=mul_le_mul (small (k+1) le_rfl) (big u 2 k (fun i hi=>small i (by omega)))
        (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
      linarith
  constructor
  · intro u k small
    cases k with
    | zero => norm_num [horner,one]
    | succ k =>
      rw [horner,one,add_sub_cancel_left,abs_mul]
      have z:=mul_le_mul (small (k+1) le_rfl) (head_bound u k (fun i hi=>small i (by omega)))
        (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
      linarith
  · intro u t ht zero k small steps
    cases k with
    | zero =>
      have ds:=steps 0 le_rfl
      simp only [zero,sub_zero] at ds
      simp only [horner,add_sub_cancel_left,abs_mul]
      have h:=mul_le_mul ds low (abs_nonneg _) (by positivity : 0≤2*t)
      linarith
    | succ k =>
      let v:=horner b u 1 (k+1)
      let w:=horner b u 1 k
      have vb : |v|≤1:=head_bound u _ (fun i hi=>small i (by omega))
      have h:=horner_change (b:=b') ht std zero 1 k (fun i hi=>small i (by omega))
        (fun i hi=>steps i (by omega))
      have eqd : horner b' u 1 (k+1)-horner b' u 1 k=(1/6:ℝ)*(v-w) := by
        dsimp only [v,w,b'];rw [horner_scale,horner_scale];ring
      rw [eqd,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/6)] at h
      have dw : |v-w|≤18*t:=by linarith only [h]
      have eq : horner b u 0 (k+1+1)-horner b u 0 (k+1)=
          (u (k+1+1)-u (k+1))*v+u (k+1)*(v-w) := by
        change (b 0+u (k+1+1)*v)-(b 0+u (k+1)*w)=_
        ring
      rw [eq]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      have h₁:=mul_le_mul (steps (k+1) le_rfl) vb (abs_nonneg _) (by positivity : 0≤2*t)
      have h₂:=mul_le_mul (small (k+1) (by omega)) dw (abs_nonneg _) (by norm_num : (0:ℝ)≤1/8)
      linarith

theorem coefficient_56 (j : ℕ) :
    ((j:ℝ)+1)*56^(j+1)/31≤6*64^j := by
  by_cases sm : j≤6
  · interval_cases j <;> norm_num
  · have base : ∀ k:ℕ, 6≤k → ((k:ℝ)+1)*56^(k+1)/31≤6*64^k := by
      intro k lo
      induction k,lo using Nat.le_induction with
      | base => norm_num
      | succ i ge ih =>
        have e : (6:ℝ) ≤ (i:ℝ) := by exact_mod_cast ge
        have h : ((i:ℝ)+2)*56≤((i:ℝ)+1)*64:=by linarith
        have mult:=mul_le_mul_of_nonneg_right h (by positivity : 0≤(56:ℝ)^(i+1))
        push_cast
        rw [pow_succ (56:ℝ) (i+1),pow_succ (64:ℝ) i]
        nlinarith only [ih,mult]
    exact base j (by omega)

end LinearShell
#print axioms LinearShell.stability_of_six
#print axioms LinearShell.coefficient_56
