import OMAStatements.S_mo_412654

/-! The tail vanishes precisely on the rank-k locus.
Single-row matrices span every matrix by a convex average after scaling. -/

namespace OMA.S_mo_412654
open Finset

lemma zero_on_matrices {m n : ℕ} (hm : 0 < m) (_hn : 0 < n)
    (F : Matrix (Fin m) (Fin n) ℝ → ℝ) (hc : ConvexOn ℝ Set.univ F)
    (hnn : ∀ A, 0 ≤ F A) (hz : ∀ A, A.rank ≤ 1 → F A = 0) : ∀ A, F A = 0 := by
  classical
  intro A
  let v (i : Fin m) := Matrix.vecMulVec (fun j : Fin m => if j=i then (m:ℝ) else 0) (A i)
  let w := (m:ℝ)⁻¹
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum : (∑ _i : Fin m, w)=1 := by simp [w,hm']
  have hw : 0 ≤ w := by dsimp [w];positivity
  have hdecomp : (∑ i : Fin m, w • v i)=A := by
    ext j k
    simp [v,w,Matrix.vecMulVec,Matrix.sum_apply,ite_mul,mul_ite,hm']
  have hv (i : Fin m) : F (v i)=0 := hz _ (Matrix.rank_vecMulVec_le _ _)
  have h := hc.map_sum_le (fun (_ : Fin m) _ => hw) hsum (fun i _ => Set.mem_univ (v i))
  rw [hdecomp] at h
  simp only [hv,smul_zero,Finset.sum_const_zero] at h
  exact h.antisymm (hnn A)

end OMA.S_mo_412654

namespace OMA.S_mo_412654

open Polynomial Matrix

private lemma tail_zero_iff {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    tailNorm k A = 0 ↔ A.rank ≤ k := by
  let T := Matrix.toEuclideanLin A
  have hr : Module.finrank ℝ T.range=A.rank := by
    exact (A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm
  change Real.sqrt (∑ i ∈ Finset.Ico k m, (T.singularValues i)^2)=0 ↔ _
  constructor
  · intro h
    by_contra! hh
    have hm := A.rank_le_height
    have hi : k ∈ Finset.Ico k m := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
    have hs := T.singularValues_pos_iff_lt_finrank_range.mpr (hr ▸ hh)
    have hle := Finset.single_le_sum (s:=Finset.Ico k m)
      (f:=fun i => (T.singularValues i)^2) (fun i _ => sq_nonneg _) hi
    exact (Real.sqrt_pos.mpr ((sq_pos_of_pos hs).trans_le hle)).ne' h
  · intro h
    have hz (i : ℕ) (hi : i ∈ Finset.Ico k m) : T.singularValues i=0 :=
      T.singularValues_eq_zero_iff_le_finrank_range.mpr (hr ▸ h.trans (Finset.mem_Ico.mp hi).1)
    simp [Finset.sum_eq_zero (fun i hi => by rw [hz i hi]; norm_num : ∀ i ∈ Finset.Ico k m, (T.singularValues i)^2=0)]

private lemma maximal_rank (m n : ℕ) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ, A.rank = min m n := by
  let l := min m n
  let A : Matrix (Fin m) (Fin n) ℝ := fun i j => if i.val=j.val then 1 else 0
  let r : Fin l → Fin m := Fin.castLE (min_le_left _ _)
  let c : Fin l → Fin n := Fin.castLE (min_le_right _ _)
  have hid : A.submatrix r c = (1 : Matrix (Fin l) (Fin l) ℝ) := by
    ext i j
    change (if i.val=j.val then (1:ℝ) else 0) = (1 : Matrix (Fin l) (Fin l) ℝ) i j
    simp [Matrix.one_apply,Fin.ext_iff]
  have h := A.rank_submatrix_le r c
  rw [hid,Matrix.rank_one,Fintype.card_fin] at h
  exact ⟨A,le_antisymm (le_min A.rank_le_height A.rank_le_width) h⟩

lemma classification (m n k : ℕ) (hk : 0 < k) :
    ConvexOn ℝ Set.univ (tailNorm (m:=m) (n:=n) k) ↔ min m n ≤ k := by
  constructor
  · intro hc
    by_contra! h
    obtain ⟨A,hA⟩ := maximal_rank m n
    have hzero := zero_on_matrices (m:=m) (n:=n) (by omega) (by omega) (tailNorm k) hc
      (fun _ => Real.sqrt_nonneg _) (fun B hB => (tail_zero_iff k B).mpr (hB.trans hk))
    have := (tail_zero_iff k A).mp (hzero A)
    omega
  · intro h
    have he : (tailNorm (m:=m) (n:=n) k) = fun _ => 0 := by
      funext A
      exact (tail_zero_iff k A).mpr ((le_min A.rank_le_height A.rank_le_width).trans h)
    rw [he]
    exact convexOn_const _ convex_univ

end OMA.S_mo_412654

theorem OMA.solution : type_of% @OMA.S_mo_412654.main := OMA.S_mo_412654.classification
