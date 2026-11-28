import OMAStatements.S_mo_133105

namespace OMA.S_mo_133105
def witness (n : ℕ) : ℕ :=
  if n%2=0 then (2^(n/2))^2 else (2*2^(n/2))^2 - 2*2^(n/2)
private theorem witness_even (k : ℕ) : witness (2*k) = (2^k)^2 := by
  simp [witness,Nat.mul_comm 2 k]
private theorem witness_odd (k : ℕ) : witness (2*k+1) = (2*2^k)^2-2*2^k := by
  have hm : (2*k+1)%2=1 := by omega
  have hd : (2*k+1)/2=k := by omega
  simp [witness,hm,hd]
theorem witness_strict : StrictMono witness := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [witness_even,witness_odd]
    have hp : 0 < 2^k := by positivity
    have h₁ : 2*2^k ≤ (2*2^k)^2 := by nlinarith [Nat.one_le_iff_ne_zero.mpr hp.ne']
    have h₂ := Nat.sub_add_cancel h₁
    nlinarith [sq_nonneg ((2^k : ℕ)-1), Nat.one_le_iff_ne_zero.mpr hp.ne']
  · rw [show 2*k+1+1=2*(k+1) by omega,witness_odd,witness_even,pow_succ (2:ℕ) k]
    have hp : 0 < 2^k := by positivity
    have h₁ : 2*2^k ≤ (2*2^k)^2 := by nlinarith [Nat.one_le_iff_ne_zero.mpr hp.ne']
    have h₂ := Nat.sub_add_cancel h₁
    nlinarith
theorem witness_growth (n : ℕ) : 2^n ≤ witness n := by
  obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [witness_even, Nat.mul_comm 2 k,pow_mul]
  · rw [witness_odd,pow_succ,Nat.mul_comm 2 k,pow_mul]
    have hp : 0 < 2^k := by positivity
    have h₁ : 2*2^k ≤ (2*2^k)^2 := by nlinarith [Nat.one_le_iff_ne_zero.mpr hp.ne']
    have h₂ := Nat.sub_add_cancel h₁
    have h₃ := Nat.mul_le_mul_left (2^k) (Nat.one_le_iff_ne_zero.mpr hp.ne')
    nlinarith
theorem ratio_odd (k : ℕ) : ratio witness witness_strict.monotone (2*k+1) =
    1 - (1/2 : ℝ)^(k+1) := by
  change (witness (2*k+1) : ℝ)/(witness (2*k+1+1) : ℝ) = _
  rw [show 2*k+1+1=2*(k+1) by omega,witness_odd,witness_even]
  have hp : 0 < 2^k := by positivity
  have h₁ : 2*2^k ≤ (2*2^k)^2 := by nlinarith [Nat.one_le_iff_ne_zero.mpr hp.ne']
  rw [Nat.cast_sub h₁]
  push_cast
  rw [one_div,inv_pow,pow_succ]
  field_simp
  ring
end OMA.S_mo_133105

namespace OMA.S_mo_133105
private noncomputable def oddMask : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ => if n%2=1 then (1:ℝ) else 0) 1 (by intro n; split_ifs <;> norm_num)
private theorem oddMask_val (n : ℕ) : oddMask n = if n%2=1 then 1 else 0 := rfl
private theorem shift_val (x : Seq) (n : ℕ) : shift x n = x (n+1) := rfl
theorem idempotent_bound (p : Seminorm ℝ Seq) (hp : admissible p) (hne : p ≠ 0) (x : Seq)
    (hodd : ∀ k, x (2*k+1) = 1-(1/2:ℝ)^(k+1)) : 1 ≤ p x := by
  have h1 : 0 < p 1 := by
    by_contra! h
    apply hne
    ext u
    have hmul := hp.2 1 u
    simp only [one_mul] at hmul
    have hz : p 1=0 := le_antisymm h (apply_nonneg _ _)
    simpa [hz] using le_antisymm (by simpa [hz] using hmul) (apply_nonneg p u)
  have parts : oddMask + shift oddMask = 1 := by
    ext n
    change oddMask n + oddMask (n+1) = 1
    simp only [oddMask_val]
    split_ifs <;> norm_num <;> omega
  have he : 0 < p oddMask := by
    have hh := map_add_le_add p oddMask (shift oddMask)
    rw [parts,hp.1] at hh
    linarith
  let w := oddMask - x*oddMask
  have hw (n : ℕ) : w n = oddMask n - x n * oddMask n := rfl
  have hscale : shift (shift w) = (1/2:ℝ) • w := by
    ext n
    change w (n+1+1) = (1/2:ℝ)*w n
    obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [hw,oddMask_val,Nat.add_mod]
    · rw [show 2*k+1+1+1=2*(k+1)+1 by omega]
      simp [hw,oddMask_val,hodd,pow_succ]
      ring
  have hw0 : p w=0 := by
    have hh := congrArg (fun z : Seq => p z) hscale
    change p (shift (shift w)) = p ((1/2:ℝ) • w) at hh
    rw [hp.1,hp.1,map_smul_eq_mul] at hh
    norm_num at hh
    linarith
  have hh := map_add_le_add p (x*oddMask) w
  rw [show x*oddMask+w=oddMask by dsimp [w]; abel,hw0,add_zero] at hh
  have hb := hh.trans (hp.2 x oddMask)
  nlinarith
end OMA.S_mo_133105

open OMA.S_mo_133105

theorem OMA.solution : type_of% @OMA.S_mo_133105.main := by
  have hsec (p : Seminorm ℝ Seq) (hp : admissible p) (hn : p ≠ 0) :
      1 ≤ p (ratio witness witness_strict.monotone) :=
    idempotent_bound p hp hn _ ratio_odd
  refine ⟨⟨witness,witness_strict,witness_growth,hsec⟩,?_,?_⟩
  · intro p hp
    constructor
    · intro hall
      by_contra hne
      have hpos (n : ℕ) : 0 < witness n := (pow_pos (by norm_num : 0 < (2:ℕ)) n).trans_le (witness_growth n)
      have hex : ∃ c r : ℝ, 0 < c ∧ 1 < r ∧ ∀ n, c*r^n ≤ witness n := by
        refine ⟨1,2,by norm_num,by norm_num,?_⟩
        intro n
        rw [one_mul]
        exact_mod_cast witness_growth n
      exact (not_lt_of_ge (hsec p hp hne)) (hall witness witness_strict hpos hex)
    · rintro rfl f hf _ _
      simp
  · let f (n : ℕ) := 2*(n+1)
    let g (n : ℕ) := n+1
    have hf : StrictMono f := by intro i j h; dsimp [f]; omega
    have hg : StrictMono g := by intro i j h; dsimp [g]; omega
    refine ⟨f,g,hf,hg,fun n => by dsimp [f,g]; omega,?_⟩
    ext n
    change ((2*(n+1) : ℕ):ℝ)/((2*(n+1+1) : ℕ):ℝ) = ((n+1:ℕ):ℝ)/((n+1+1:ℕ):ℝ)
    push_cast
    field_simp
