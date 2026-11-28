import OMAStatements.S_mo_462055

namespace OMA.S_mo_462055

open Filter
open scoped Topology

lemma cond_log {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hp : ∀ i j, 0 < C i j)
    (hpow : ∀ t : ℝ, 0 < t → (pw C t).PosSemidef) (v : Fin n → ℝ) (hv : ∑ i, v i = 0) :
    0 ≤ ∑ i, ∑ j, v i * Real.log (C i j) * v j := by
  let q (t : ℝ) := ∑ i, ∑ j, v i * (C i j ^ t) * v j
  have hz : q 0 = 0 := by simp [q, ← Finset.mul_sum, hv]
  have hd : HasDerivAt q (∑ i, ∑ j, v i * Real.log (C i j) * v j) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    have h : HasDerivAt (fun t : ℝ => C i j ^ t) (Real.log (C i j)) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_rpow (hp i j)
    exact (h.const_mul (v i)).mul_const (v j)
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have H := (hpow t ht).dotProduct_mulVec_nonneg v
  have hq : 0 ≤ q t := by
    simpa [q, Matrix.mulVec, dotProduct, pw, Finset.mul_sum, mul_assoc] using H
  rw [slope_def_field, hz, sub_zero, sub_zero]
  exact div_nonneg hq ht.le

end OMA.S_mo_462055

namespace OMA.S_mo_462055
open Matrix Filter
open scoped Topology
lemma entry_exp {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (h : G.PosSemidef) :
    (Matrix.of (fun i j => Real.exp (G i j))).PosSemidef := by
  let K (d : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => G i j ^ d)
  have hK (d : ℕ) : (K d).PosSemidef := by
    induction d with
    | zero =>
      have he : K 0=vecMulVec (fun _ : Fin n => (1:ℝ)) (star (fun _ : Fin n => (1:ℝ))) := by
        ext i j;simp [K,vecMulVec]
      rw [he];exact posSemidef_vecMulVec_self_star _
    | succ d ih =>
      have he : K (d+1)=Matrix.hadamard (K d) G := by ext i j;simp [K,pow_succ,Matrix.hadamard]
      rw [he];exact ih.hadamard h
  let A (m : ℕ) := ∑ d ∈ Finset.range m, (d.factorial:ℝ)⁻¹ • K d
  have hA (m : ℕ) : (A m).PosSemidef :=
    posSemidef_sum _ (fun d _ => (hK d).smul (by positivity : 0 ≤ (d.factorial:ℝ)⁻¹))
  have hlim (i j : Fin n) : Tendsto (fun m => A m i j) atTop (𝓝 (Real.exp (G i j))) := by
    have hh := (NormedSpace.expSeries_div_hasSum_exp (G i j)).tendsto_sum_nat
    simpa [A,K,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul,Real.exp_eq_exp_ℝ] using hh
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    have hs : G j i=G i j := by simpa using h.1.apply i j
    simp [Matrix.conjTranspose_apply,hs]
  · intro x
    have hc : Tendsto (fun m => star x ⬝ᵥ (A m *ᵥ x)) atTop
        (𝓝 (star x ⬝ᵥ ((Matrix.of (fun i j => Real.exp (G i j))) *ᵥ x))) := by
      unfold dotProduct mulVec
      exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun j _ => (hlim i j).mul_const (x j))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hc (fun m => (hA m).dotProduct_mulVec_nonneg x)

end OMA.S_mo_462055

namespace OMA.S_mo_462055

open scoped MatrixOrder

lemma realize {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hp : ∀ i j, 0 < C i j)
    (hs : C.IsSymm) (hd : ∀ i, C i i = 1) (a : Fin n) (h : (anch C a).PosSemidef) :
    Gaussian C := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i l => B l i,?_⟩
  intro i j
  have gram (u v : Fin n) : ∑ l, B l u * B l v = anch C a u v := by
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M u v) hB.symm
    simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose] using e
  have dist : ∑ l, (B l i-B l j)^2 = anch C a i i + anch C a j j - 2*anch C a i j := by
    simp_rw [show ∀ l, (B l i-B l j)^2=B l i*B l i+B l j*B l j-2*(B l i*B l j) from fun l => by ring]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,gram,gram,gram]
  have hdist : ∑ l, (B l i-B l j)^2 = - Real.log (C i j) := by
    rw [dist]
    simp only [anch,Matrix.of_apply,hd,Real.log_one,hs.apply i a,hs.apply j a]
    ring
  rw [hdist,neg_neg,Real.exp_log (hp _ _)]

end OMA.S_mo_462055

namespace OMA.S_mo_462055

open Matrix Finset

lemma anchor_positive {n} (C : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (hs : C.IsSymm)
    (hd : ∀ i, C i i=1)
    (hq : ∀ w : Fin n → ℝ, ∑ i,w i=0 → 0 ≤ ∑ i, ∑ j, w i * Real.log (C i j) * w j) :
    (anch C a).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [anch,Matrix.of_apply,star_trivial]
    rw [hs.apply j i,hs.apply a i,hs.apply j a]
    ring
  intro v
  let L i j := Real.log (C i j)
  let s := ∑ i, v i
  let w i := v i - if i=a then s else 0
  let F i := ∑ j, v j * L i j
  have hL : L a a = 0 := by simp [L,hd]
  have hsum : ∑ i,w i=0 := by simp [w,s,sum_sub_distrib]
  have hlin (f : Fin n → ℝ) : ∑ i,w i*f i = (∑ i,v i*f i) - s*f a := by
    simp [w,sub_mul,ite_mul,sum_sub_distrib]
  have h0 := hq w hsum
  have hw : (∑ i, ∑ j, w i * L i j * w j) = ∑ i, v i*(F i-s*L i a-F a) := by
    calc
      _ = ∑ i, w i*(F i-s*L i a) := by
        apply sum_congr rfl
        intro i _
        rw [← hlin (L i),mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = (∑ i, v i*(F i-s*L i a)) - s*(F a-s*L a a) := hlin _
      _ = _ := by simp [hL,mul_sub,sum_sub_distrib,s,Finset.sum_mul]
  have hnon : 0 ≤ ∑ i, v i*(F i-s*L i a-F a) := hw ▸ h0
  have he (i : Fin n) : (∑ j, anch C a i j * v j) = (F i - s * L i a - F a)/2 := by
    change (∑ j, ((L i j - L i a - L a j)/2) * v j) = _
    rw [show (∑ j, ((L i j-L i a-L a j)/2)*v j) =
      ∑ j, (v j*L i j-v j*L i a-v j*L a j)/2 from sum_congr rfl (fun j _ => by ring)]
    rw [← Finset.sum_div]
    simp [F,s,sum_sub_distrib,Finset.sum_mul]
  change 0 ≤ ∑ i, star (v i) * ∑ j, anch C a i j * v j
  simp only [star_trivial,he,←mul_div_assoc,←Finset.sum_div]
  exact div_nonneg hnon (by norm_num)

end OMA.S_mo_462055

namespace OMA.S_mo_462055
open Matrix Finset

lemma gaussian_power {n : ℕ} (x : Fin n → Fin n → ℝ) (t : ℝ) (ht : 0<t) :
    (Matrix.of (fun i j => (Real.exp (-(∑ l, (x i l-x j l)^2)))^t)).PosSemidef := by
  classical
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of x
  let G := (2*t) • (X * X.conjTranspose)
  let Z := Matrix.of (fun i j => Real.exp (G i j))
  let d i := Real.exp (-t * ∑ l, (x i l)^2)
  let D := Matrix.diagonal d
  have hG : G.PosSemidef := (Matrix.posSemidef_self_mul_conjTranspose X).smul (by positivity)
  have hZ : Z.PosSemidef := entry_exp G hG
  have h := hZ.mul_mul_conjTranspose_same D
  have he : D * Z * D.conjTranspose =
      Matrix.of (fun i j => (Real.exp (-(∑ l, (x i l-x j l)^2)))^t) := by
    ext i j
    simp only [D,diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,star_trivial]
    simp only [Z,Matrix.of_apply,G,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.conjTranspose_apply,X,d,star_trivial,←Real.exp_add,←Real.exp_mul]
    congr 1
    simp only [neg_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  exact he ▸ h

end OMA.S_mo_462055

open OMA.S_mo_462055

theorem OMA.solution : type_of% @OMA.S_mo_462055.main := by
  intro n C
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨?_,?_,?_,?_⟩
    · apply Matrix.IsSymm.ext
      intro i j
      simp only [hx]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring
    · intro i
      simp [hx]
    · intro i j
      rw [hx]
      exact Real.exp_pos _
    · intro t ht
      simpa only [pw,hx] using gaussian_power x t ht
  · rintro ⟨hs,hd,hp,hpow⟩
    cases n with
    | zero => exact ⟨0,fun i => Fin.elim0 i⟩
    | succ m =>
      exact realize C hp hs hd 0 (anchor_positive C 0 hs hd (cond_log C hp hpow))
