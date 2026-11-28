import OMAStatements.S_mo_453669

/-! Dykema and Juschenko, Matrices of unitary moments, Corollary 2.11
(https://arxiv.org/abs/0901.0288). Finite matrix proof using a rational frame.
Credit: @connoranderson. -/

namespace OMA.S_mo_453669
open Matrix Complex Finset
open scoped ComplexOrder

private noncomputable def v : Fin 4 → Fin 2 → ℂ :=
  ![![1,0], ![0,1], ![3/5,4/5], ![3/5,4*I/5]]

private lemma unit_v (i : Fin 4) : star (v i) ⬝ᵥ v i = 1 := by
  fin_cases i <;> norm_num [v,dotProduct,Fin.sum_univ_two,Complex.ext_iff,Complex.div_re,
    Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]

private lemma relations {N : ℕ} (U : Fin 4 → Matrix.unitaryGroup (Fin N) ℂ)
    (h : ∀ i j, ((U i : Mat N)ᴴ * (U j : Mat N)).trace = (N:ℂ) * (star (v i) ⬝ᵥ v j))
    (a : Fin 4 → ℂ) (ha : ∑ i,a i • v i = 0) : ∑ i,a i • (U i : Mat N) = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  simp only [conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,h,smul_eq_mul]
  have hz : star (∑ i, a i • v i) ⬝ᵥ (∑ i,a i • v i) = 0 := by rw [ha]; simp
  simp only [star_sum,star_smul,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,
    smul_eq_mul] at hz
  calc
    _ = (N:ℂ)*(∑ i, a i * ∑ j, star (a j) * (star (v j) ⬝ᵥ v i)) := by
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hz,mul_zero]

private lemma unrepresentable (N : ℕ) (hN : 0<N) : ¬ ∃ U : Fin 4 → Matrix.unitaryGroup (Fin N) ℂ,
    ∀ i j, ((U i : Mat N)ᴴ * (U j : Mat N)).trace / (N:ℂ) = star (v i) ⬝ᵥ v j := by
  rintro ⟨U,h⟩
  have h' (i j) : ((U i : Mat N)ᴴ*(U j : Mat N)).trace=(N:ℂ)*(star (v i) ⬝ᵥ v j) := by
    rw [mul_comm]
    exact (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp (h i j)
  let A := (U 0 : Mat N)
  let B := (U 1 : Mat N)
  have lin (k : Fin 4) (s : ℂ) (hk : k=2 ∨ k=3)
      (coef : ∑ i, (![3/5,s,if k=2 then -1 else 0,if k=3 then -1 else 0] : Fin 4 → ℂ) i • v i = 0) :
      (U k : Mat N)=(3/5:ℂ) • A+s • B := by
    have hh := relations U h' _ coef
    rcases hk with rfl|rfl <;> simp [Fin.sum_univ_succ,A,B] at hh ⊢
    all_goals
      symm
      apply sub_eq_zero.mp
      convert hh using 1
      abel
  have e₂ := lin 2 (4/5) (Or.inl rfl) (by
    ext i; fin_cases i <;> norm_num [Fin.sum_univ_succ,v,Pi.smul_apply,smul_eq_mul] <;> decide)
  have e₃ := lin 3 (4*I/5) (Or.inr rfl) (by
    ext i; fin_cases i <;> norm_num [Fin.sum_univ_succ,v,Pi.smul_apply,smul_eq_mul] <;> decide)
  have hA : Aᴴ*A=1 := (U 0).2.1
  have hB : Bᴴ*B=1 := (U 1).2.1
  have unit_comb (k : Fin 4) (s : ℂ) (he : (U k : Mat N)=(3/5:ℂ) • A+s • B) :
      ((3/5:ℂ) * star (3/5:ℂ)) • (1:Mat N) + ((3/5:ℂ) * star s) • (Bᴴ*A) +
        ((s * star (3/5:ℂ)) • (Aᴴ*B) + (s*star s) • (1:Mat N)) = 1 := by
    have hh : (U k : Mat N)ᴴ*(U k : Mat N)=1 := (U k).2.1
    rw [he] at hh
    simpa only [conjTranspose_add,conjTranspose_smul,add_mul,mul_add,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hA,hB] using hh
  have h₂ := unit_comb 2 _ e₂
  have h₃ := unit_comb 3 _ e₃
  have hz : Aᴴ*B=0 := by
    ext i j
    have x := congrArg (fun D : Mat N => D i j) h₂
    have y := congrArg (fun D : Mat N => D i j) h₃
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at x y
    norm_num [map_div₀] at x y
    change (Aᴴ*B) i j=0
    linear_combination (norm := (ring_nf; simp [Complex.I_sq,show I^3 = -I by rw [pow_succ,Complex.I_sq]; ring])) (25/24:ℂ)*x-(25/24:ℂ)*I*y
  have hA' : A*Aᴴ=1 := (U 0).2.2
  have zB := congrArg (fun D : Mat N => A*D) hz
  simp only [← Matrix.mul_assoc,hA',one_mul,mul_zero] at zB
  rw [zB,mul_zero] at hB
  let i : Fin N := ⟨0,hN⟩
  simpa using congrArg (fun D : Mat N => D i i) hB

end OMA.S_mo_453669

theorem OMA.solution : type_of% @OMA.S_mo_453669.main := by
  exact ⟨OMA.S_mo_453669.v,OMA.S_mo_453669.unit_v,OMA.S_mo_453669.unrepresentable⟩
