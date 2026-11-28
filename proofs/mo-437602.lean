import OMAStatements.S_mo_437602

/-! Finite-dimensional Courant–Fischer bounds.
Port of Jon Crall's discrete min-max proof from Erotemic/mathlib4,
commit 695af67e71ef73beecc3c15fd3f3546da1adbe9b.
Copyright (c) 2026 Jon Crall. All rights reserved. Used under Apache-2.0.
The upper-direction proof allows larger subspaces. Adapted from the project proof of OeisA69191.conjecture_2.R1.H2. -/
-- Credit: @marcusbuffett

section
open scoped InnerProductSpace
open Module (finrank)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}

private noncomputable def specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E) (p : Fin n → Prop) :
    Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range (fun i : {i : Fin n // p i} => b i))

private theorem finrank_specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E) (p : Fin n → Prop)
    [DecidablePred p] :
    finrank 𝕜 (specSubspace b p) = (Finset.univ.filter p).card := by
  rw [specSubspace,
    finrank_span_eq_card (b := fun i : {i : Fin n // p i} => b i)
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_subtype]

private theorem repr_eq_zero_of_mem_specSubspace (b : OrthonormalBasis (Fin n) 𝕜 E)
    (p : Fin n → Prop) {x : E} (hx : x ∈ specSubspace b p) {i : Fin n} (hi : ¬ p i) :
    b.repr x i = 0 := by
  rw [b.repr_apply_apply]
  
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨j, rfl⟩
    refine b.inner_eq_zero ?_
    rintro rfl
    exact hi j.2
  · rw [inner_zero_right]
  · intro y z _ _ hy hz
    rw [inner_add_right, hy, hz, add_zero]
  · intro a y _ hy
    rw [inner_smul_right, hy, mul_zero]

private theorem sum_sq_norm_repr_eq_sq_norm (b : OrthonormalBasis (Fin n) 𝕜 E) (x : E) :
    ∑ i : Fin n, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [b.repr_apply_apply]
  exact b.sum_sq_norm_inner_right x

variable [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}

namespace LinearMap.IsSymmetric

theorem re_inner_map_self_eq_sum_eigenvalues_mul_sq
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜
      = ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  have key : ⟪T x, x⟫_𝕜
      = ((∑ i : Fin n,
          hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← (hT.eigenvectorBasis hn).repr.inner_map_map (T x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, hT.eigenvectorBasis_apply_self_apply, map_mul, RCLike.conj_ofReal,
      mul_left_comm, RCLike.mul_conj]
  rw [key, RCLike.ofReal_re]

private theorem re_inner_map_self_le_of_mem_specSubspace
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {p : Fin n → Prop} {c : ℝ}
    (hc : ∀ i, p i → hT.eigenvalues hn i ≤ c)
    {x : E} (hx : x ∈ specSubspace (hT.eigenvectorBasis hn) p) :
    RCLike.re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [re_inner_map_self_eq_sum_eigenvalues_mul_sq hT hn x,
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [repr_eq_zero_of_mem_specSubspace b p hx hp]; simp

private theorem le_re_inner_map_self_of_mem_specSubspace
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {p : Fin n → Prop} {c : ℝ}
    (hc : ∀ i, p i → c ≤ hT.eigenvalues hn i)
    {x : E} (hx : x ∈ specSubspace (hT.eigenvectorBasis hn) p) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  set b := hT.eigenvectorBasis hn
  rw [re_inner_map_self_eq_sum_eigenvalues_mul_sq hT hn x,
    show c * ‖x‖ ^ 2 = ∑ i : Fin n, c * ‖b.repr x i‖ ^ 2 by
      rw [← Finset.mul_sum, sum_sq_norm_repr_eq_sq_norm]]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · exact mul_le_mul_of_nonneg_right (hc i hp) (sq_nonneg _)
  · rw [repr_eq_zero_of_mem_specSubspace b p hx hp]; simp

private theorem card_filter_le (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => k ≤ i)).card = n - (k : ℕ) := by
  have : (Finset.univ.filter (fun i : Fin n => k ≤ i)).card
      = (Finset.Ici k).card := by
    congr 1
    ext i
    simp [Finset.mem_Ici]
  rw [this, Fin.card_Ici]

private theorem card_filter_ge (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n => i ≤ k)).card = (k : ℕ) + 1 := by
  have : (Finset.univ.filter (fun i : Fin n => i ≤ k)).card
      = (Finset.Iic k).card := by
    congr 1
    ext i
    simp [Finset.mem_Iic]
  rw [this, Fin.card_Iic]

theorem exists_unit_vector_re_inner_le_eigenvalue
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n)
    (V : Submodule 𝕜 E) (hV : (k : ℕ) + 1 ≤ finrank 𝕜 V) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ RCLike.re ⟪T x, x⟫_𝕜 ≤ hT.eigenvalues hn k := by
  set b := hT.eigenvectorBasis hn
  set W := specSubspace b (fun i : Fin n => k ≤ i) with hW
  have hWdim : finrank 𝕜 W = n - (k : ℕ) := by
    rw [hW, finrank_specSubspace, card_filter_le]
  
  have hsum : n < finrank 𝕜 V + finrank 𝕜 W := by
    rw [hWdim]
    have hk : (k : ℕ) < n := k.2
    omega
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    have hle := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hbot, finrank_bot, add_zero] at hle
    have hsup : finrank 𝕜 (↑(V ⊔ W) : Submodule 𝕜 E) ≤ n := by
      rw [← hn]; exact Submodule.finrank_le _
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzV, hzW⟩ := Submodule.mem_inf.mp hz
  have hz0' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  set x := ((‖z‖⁻¹ : ℝ) : 𝕜) • z with hx
  have hnx : ‖x‖ = 1 := by
    rw [hx, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hz0']
  refine ⟨x, V.smul_mem _ hzV, hnx, ?_⟩

  have hxW : x ∈ W := W.smul_mem _ hzW
  calc RCLike.re ⟪T x, x⟫_𝕜
      ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 :=
        re_inner_map_self_le_of_mem_specSubspace hT hn
          (fun _ hik => hT.eigenvalues_antitone hn hik) hxW
    _ = hT.eigenvalues hn k := by rw [hnx]; ring

theorem forall_unit_vector_eigenvalue_le_re_inner
    (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (k : Fin n) :
    ∃ V : Submodule 𝕜 E, finrank 𝕜 V = (k : ℕ) + 1 ∧
      ∀ x ∈ V, ‖x‖ = 1 → hT.eigenvalues hn k ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  set b := hT.eigenvectorBasis hn
  refine ⟨specSubspace b (fun i : Fin n => i ≤ k), ?_, ?_⟩
  · rw [finrank_specSubspace, card_filter_ge]
  · intro x hxV hnx

    calc hT.eigenvalues hn k
        = hT.eigenvalues hn k * ‖x‖ ^ 2 := by rw [hnx]; ring
      _ ≤ RCLike.re ⟪T x, x⟫_𝕜 :=
          le_re_inner_map_self_of_mem_specSubspace hT hn
            (fun _ hik => hT.eigenvalues_antitone hn hik) hxV

end LinearMap.IsSymmetric
end

namespace OMA.S_mo_437602
open Module LinearMap
open scoped InnerProductSpace
variable {𝕜 E F G H : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F] [InnerProductSpace 𝕜 G] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 H]

private lemma ray_norm (T : E →ₗ[𝕜] F) (x : E) :
    RCLike.re ⟪(T.adjoint.comp T) x,x⟫_𝕜 = ‖T x‖^2 := by
  rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left,inner_self_eq_norm_sq]

private lemma top_space (T : E →ₗ[𝕜] F) {i : ℕ} (hi : i<finrank 𝕜 E) :
    ∃ U : Submodule 𝕜 E, finrank 𝕜 U=i+1 ∧ ∀ x∈U, T.singularValues i * ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨U,hU,h⟩ := T.isSymmetric_adjoint_comp_self.forall_unit_vector_eigenvalue_le_re_inner
    rfl ⟨i,hi⟩
  refine ⟨U,hU,?_⟩
  have hunit (y) (hy : y∈U) (hn : ‖y‖=1) : T.singularValues i ≤ ‖T y‖ := by
    have hh := h y hy hn
    rw [← T.sq_singularValues_fin rfl ⟨i,hi⟩,ray_norm] at hh
    exact (sq_le_sq₀ (T.singularValues_nonneg _) (norm_nonneg _)).mp hh
  intro x hx
  by_cases hz : x=0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  let a : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
  have ha : ‖a‖ = ‖x‖⁻¹ := by simp [a]
  have hu : ‖a • x‖=1 := by rw [norm_smul,ha,inv_mul_cancel₀ hp.ne']
  have hh := hunit (a • x) (U.smul_mem _ hx) hu
  rw [map_smul,norm_smul,ha,← div_eq_inv_mul] at hh
  exact (le_div_iff₀ hp).mp hh

private lemma sv_ideal (L : F →ₗ[𝕜] G) (A : E →ₗ[𝕜] F) (R : H →ₗ[𝕜] E)
    (hL : ∀ y, ‖L y‖ ≤ ‖y‖) (hR : ∀ x, ‖R x‖ ≤ ‖x‖) (i : ℕ) :
    (L.comp (A.comp R)).singularValues i ≤ A.singularValues i := by
  let T := L.comp (A.comp R)
  change T.singularValues i ≤ A.singularValues i
  by_cases hpos : 0 < T.singularValues i
  · have hi : i < finrank 𝕜 H := by
      by_contra! hh
      exact hpos.ne' (T.singularValues_of_finrank_le hh)
    obtain ⟨U,hU,hlo⟩ := top_space T hi
    let f : U →ₗ[𝕜] E := R.comp U.subtype
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      have hr : R u.val=0 := hu
      have ht : T u.val=0 := by simp [T,hr]
      have hh := hlo u.val u.property
      rw [ht,norm_zero] at hh
      apply Subtype.ext
      apply norm_eq_zero.mp
      exact le_antisymm (by by_contra! hnorm; exact (not_lt_of_ge hh) (mul_pos hpos hnorm)) (norm_nonneg _)
    have hdim := (LinearEquiv.ofInjective f hf).finrank_eq
    have hV : i+1 ≤ finrank 𝕜 f.range := by omega
    have hin : i < finrank 𝕜 E := by have := Submodule.finrank_le f.range; omega
    obtain ⟨y,hy,hn,hsmall⟩ := A.isSymmetric_adjoint_comp_self.exists_unit_vector_re_inner_le_eigenvalue
      rfl ⟨i,hin⟩ f.range hV
    rw [ray_norm,← A.sq_singularValues_fin rfl ⟨i,hin⟩] at hsmall
    have hs := (sq_le_sq₀ (norm_nonneg _) (A.singularValues_nonneg _)).mp hsmall
    obtain ⟨u,hu⟩ := hy
    change R u.val = y at hu
    have hu1 : 1 ≤ ‖u.val‖ := by rw [← hn,← hu]; exact hR _
    calc
      T.singularValues i ≤ T.singularValues i * ‖u.val‖ := le_mul_of_one_le_right hpos.le hu1
      _ ≤ ‖T u.val‖ := hlo _ u.property
      _ ≤ ‖A y‖ := by rw [← hu]; exact hL _
      _ ≤ _ := hs
  · exact (le_of_not_gt hpos).trans (A.singularValues_nonneg _)
end OMA.S_mo_437602

namespace OMA.S_mo_437602
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type} [RCLike 𝕜]
private lemma mat_contract {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) (hm : ‖M‖≤1)
    (x : EuclideanSpace 𝕜 (Fin k)) : ‖M.toEuclideanLin x‖ ≤ ‖x‖ := by
  exact (M.l2_opNorm_mulVec x).trans (mul_le_of_le_one_left (norm_nonneg _) hm)
private lemma mat_ideal {a b c d : ℕ} (L : Matrix (Fin a) (Fin b) 𝕜)
    (A : Matrix (Fin b) (Fin c) 𝕜) (R : Matrix (Fin c) (Fin d) 𝕜)
    (hL : ‖L‖≤1) (hR : ‖R‖≤1) (i : ℕ) : sv (L*A*R) i ≤ sv A i := by
  have hh : (L*A*R).toEuclideanLin = L.toEuclideanLin.comp (A.toEuclideanLin.comp R.toEuclideanLin) := by
    apply LinearMap.ext
    intro x
    change WithLp.toLp 2 ((L*A*R) *ᵥ WithLp.ofLp x) =
      WithLp.toLp 2 (L *ᵥ (A *ᵥ (R *ᵥ WithLp.ofLp x)))
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  unfold sv
  rw [hh]
  exact sv_ideal _ _ _ (mat_contract L hL) (mat_contract R hR) i
private lemma ortho_norm {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    (hm : M.conjTranspose*M=1) : ‖M‖≤1 := by
  cases k with
  | zero => rw [Subsingleton.elim M 0,norm_zero]; norm_num
  | succ k =>
    have hh := Matrix.l2_opNorm_conjTranspose_mul_self M
    rw [hm,norm_one] at hh
    nlinarith [norm_nonneg M]
end OMA.S_mo_437602

open OMA.S_mo_437602 Matrix Finset
open scoped Matrix.Norms.L2Operator
theorem OMA.solution : type_of% @OMA.S_mo_437602.main := by
  refine ⟨fun _ _ _ _ _ _ => mat_ideal,?_⟩
  intro 𝕜 _ n k A M₁ M₂ h1 h2 r p hp
  apply Finset.sum_le_sum
  intro i _
  apply Real.rpow_le_rpow ((M₁.conjTranspose*A*M₂).toEuclideanLin.singularValues_nonneg i) _ hp
  exact mat_ideal _ _ _ (by simpa only [Matrix.l2_opNorm_conjTranspose] using ortho_norm M₁ h1)
    (ortho_norm M₂ h2) i
