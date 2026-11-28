import OMAStatements.S_mo_401929

/-! Rank-two correction and finite planar witnesses for rostader’s MathOverflow question 401929.
Credit: @connoranderson. -/

namespace OMA.S_mo_401929
open Matrix Finset

private lemma correction {T n : ℕ} (x : Fin T → Vec n) (e : Vec n) :
    gram (fun t => x t+e)-gram x =
      vecMulVec ((∑ t,x t)+(T:ℝ) • e) e+vecMulVec e (∑ t,x t) := by
  ext i j
  simp only [gram,Matrix.sub_apply,Matrix.sum_apply,vecMulVec_apply,Pi.add_apply,
    Matrix.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [add_mul,mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  ring

private lemma low_rank {n : ℕ} (a b c d : Vec n) :
    (vecMulVec a b+vecMulVec c d).rank ≤ 2 := by
  let L : Matrix (Fin n) (Fin 2) ℝ := fun i j => ![a i,c i] j
  let R : Matrix (Fin 2) (Fin n) ℝ := fun i j => ![b j,d j] i
  have he : vecMulVec a b+vecMulVec c d=L*R := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp [L,R,vecMulVec]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width

private lemma bil_outer {n} (a b u : Vec n) :
    u ⬝ᵥ ((vecMulVec a b) *ᵥ u) = (u ⬝ᵥ a)*(b ⬝ᵥ u) := by
  simp only [vecMulVec_mulVec,dotProduct_smul]
  change (u ⬝ᵥ a)*(b ⬝ᵥ u) = _; rfl

private lemma common {n T : ℕ} (x : Fin T → Vec n) (e u : Vec n) (hu : u≠0) (he : u ⬝ᵥ e=0)
    (a b : ℝ) (ha : gram x *ᵥ u=a • u) (hb : gram (fun t=>x t+e) *ᵥ u=b • u) : a=b := by
  have H := congrArg (fun D : Mat n => u ⬝ᵥ (D *ᵥ u)) (correction x e)
  simp only [sub_mulVec,add_mulVec,dotProduct_sub,dotProduct_add,bil_outer,ha,hb,dotProduct_smul,
    smul_eq_mul,he,show e ⬝ᵥ u=0 from (dotProduct_comm ..).trans he,mul_zero,zero_mul,add_zero] at H
  have hn : u ⬝ᵥ u ≠ 0 := fun h => hu (dotProduct_self_eq_zero.mp h)
  apply mul_right_cancel₀ hn
  linarith

private noncomputable def raw (i : Fin 6) : Vec 2 :=
  if i.val=0 then ![1,0] else if i.val=1 then ![3/5,4/5] else ![-3/5,-4/5]

private noncomputable def balanced (t : Sample) : Vec 2 :=
  if t.1=0 then raw t.2 else ![raw t.2 0,-raw t.2 1]

private lemma witness :
    ∃ x y : Sample → Vec 2, (∀ t,x t ⬝ᵥ x t=1 ∧ y t ⬝ᵥ y t=1) ∧
      gram (fun t => x t+![1,0]) = !![72/5,0;0,32/5] ∧
      gram (fun t => y t+![1,0]) = !![72/5,0;0,32/5] ∧
      gram x = !![28/5,0;0,32/5] ∧ gram y = !![28/5,24/5;24/5,32/5] ∧
      (gram x).charpoly ≠ (gram y).charpoly := by
  let y (t : Sample) := raw t.2
  have hx : gram balanced=!![28/5,0;0,32/5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gram,Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,balanced,raw,vecMulVec]
  have hy : gram y=!![28/5,24/5;24/5,32/5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gram,Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,y,raw,vecMulVec]
  refine ⟨balanced,y,?_,?_,?_,hx,hy,?_⟩
  · rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;>
      norm_num [balanced,y,raw,dotProduct,Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gram,Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,balanced,raw,vecMulVec]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gram,Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,y,raw,vecMulVec]
  · intro he
    have hd : (gram balanced).det=(gram y).det := by rw [Matrix.det_eq_sign_charpoly_coeff,he,←Matrix.det_eq_sign_charpoly_coeff]
    rw [hx,hy] at hd
    norm_num [Matrix.det_fin_two] at hd

end OMA.S_mo_401929

theorem OMA.solution : type_of% @OMA.S_mo_401929.main := by
  refine ⟨?_,OMA.S_mo_401929.witness⟩
  intro T n x e
  exact ⟨OMA.S_mo_401929.correction x e,by rw [OMA.S_mo_401929.correction]; apply OMA.S_mo_401929.low_rank,
    OMA.S_mo_401929.common x e⟩
