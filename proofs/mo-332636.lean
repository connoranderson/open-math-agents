import OMAStatements.S_mo_332636
namespace OMA.S_mo_332636
open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

private abbrev em {ι : Type} (v : ι → ℝ) := WithLp.toLp 2 v
private lemma inner_pi {ι : Type} [Fintype ι] (v w : ι → ℝ) :
    inner ℝ (em v) (em w)=v ⬝ᵥ w := by
  simp [em,PiLp.inner_apply,dotProduct,mul_comm]
private lemma sq_dot {ι : Type} [Fintype ι] (v : ι → ℝ) : ‖em v‖^2=v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq,inner_pi]
private lemma bound_dot {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (C*ᵥv)| ≤ ‖C.toEuclideanLin.toContinuousLinearMap‖*(v ⬝ᵥ v) := by
  rw [← inner_pi,← sq_dot]
  have h := abs_real_inner_le_norm (em v) (em (C*ᵥv))
  have hc := C.toEuclideanLin.toContinuousLinearMap.le_opNorm (em v)
  change ‖em (C*ᵥv)‖ ≤ _ * ‖em v‖ at hc
  exact h.trans ((mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans_eq (by ring))

private lemma inner_inv {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∃ B : Matrix ι ι ℝ,A*B*A=A := by
  let f := A.toLin'
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨h,hh⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let b := g.comp h
  refine ⟨LinearMap.toMatrix' b,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
  change (f.comp b).comp f=f
  apply LinearMap.ext
  intro x
  change f (g (h ((f.rangeRestrict x : LinearMap.range f) : (ι → ℝ))))=f x
  have hh' := LinearMap.congr_fun hh (f.rangeRestrict x)
  have hg' := LinearMap.congr_fun hg (f.rangeRestrict x)
  change h ((f.rangeRestrict x : LinearMap.range f) : (ι → ℝ))=f.rangeRestrict x at hh'
  rw [hh']
  exact congrArg Subtype.val hg'

private lemma dom_perturb {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ)
    (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hk : ∀ v, A*ᵥv=0 → B*ᵥv=0) : ∃ t : ℝ, 0 < t ∧ (A+t • B).PosSemidef := by
  classical
  obtain ⟨R,hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change A=Rᵀ*R at hr
  obtain ⟨G,hg⟩ := inner_inv R
  have hb : B*(G*R)=B := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hz : R*ᵥ((G*R)*ᵥv-v)=0 := by
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.mul_assoc,hg,sub_self]
    have hd := hk _ (show A*ᵥ((G*R)*ᵥv-v)=0 by rw [hr,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero])
    simpa only [Matrix.toLin'_apply,Matrix.mulVec_sub,Matrix.mulVec_mulVec,sub_eq_zero] using hd
  have hl : Rᵀ*Gᵀ*B=B := by
    have ht := congrArg Matrix.transpose hb
    have hs : Bᵀ=B := hB
    simpa only [transpose_mul,hs] using ht
  let C := Gᵀ*B*G
  have hc : C.IsHermitian := by
    change (Gᵀ*B*G)ᵀ=Gᵀ*B*G
    rw [transpose_mul,transpose_mul,transpose_transpose,show Bᵀ=B from hB,Matrix.mul_assoc]
  have hb' : Rᵀ*C*R=B := by
    dsimp [C]
    calc
      _ = (Rᵀ*Gᵀ*B)*(G*R) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hl,hb]
  let s : ℝ := ‖C.toEuclideanLin.toContinuousLinearMap‖+1
  have hs : 0 < s := by dsimp [s];positivity
  have ha : (C+s • (1 : Matrix ι ι ℝ)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hc.add (Matrix.isHermitian_one.smul (show IsSelfAdjoint s from rfl)))
    intro v
    have hh := neg_abs_le (v ⬝ᵥ C*ᵥv)
    have hh' := bound_dot C v
    have hnn : 0 ≤ v ⬝ᵥ v := by rw [← sq_dot];positivity
    simp only [star_trivial,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_add,dotProduct_smul,smul_eq_mul]
    dsimp [s];nlinarith
  have ht := ha.conjTranspose_mul_mul_same R
  refine ⟨s⁻¹,inv_pos.mpr hs,?_⟩
  have hz := ht.smul (inv_nonneg.mpr hs.le)
  simpa [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,← hr,hb',smul_smul,
    hs.ne',add_comm] using hz

private abbrev Block (m n : ℕ) := Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ
private def slack {m n : ℕ} (c : ℝ) (R : Rect m n) : Block m n :=
  Matrix.fromBlocks 1 R Rᵀ (c^2 • 1)
private def off {m n : ℕ} (H : Rect m n) : Block m n := Matrix.fromBlocks 0 H Hᵀ 0
private lemma off_herm {m n : ℕ} (H : Rect m n) : (off H).IsHermitian := by
  change (off H)ᵀ=off H
  simp [off,Matrix.fromBlocks_transpose]
private lemma ball_iff {m n : ℕ} (c : ℝ) (hc : 0 ≤ c) (R : Rect m n) :
    (slack c R).PosSemidef ↔ specNorm R ≤ c := by
  unfold slack
  let _ : Invertible (1 : Rect m m) := ⟨1,one_mul _,mul_one _⟩
  have h := Matrix.PosDef.fromBlocks₁₁ R (c^2 • (1 : Rect n n)) (Matrix.PosDef.one (n:=Fin m) (R:=ℝ))
  change (Matrix.fromBlocks 1 R Rᵀ (c^2 • 1)).PosSemidef ↔ (c^2 • 1-Rᵀ*(1:Rect m m)⁻¹*R).PosSemidef at h
  rw [h,inv_one,Matrix.mul_one]
  have hh : (c^2 • (1 : Rect n n)-Rᵀ*R).IsHermitian :=
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (c^2) from rfl)).sub (Matrix.isHermitian_conjTranspose_mul_self R)
  have hq (v : Fin n → ℝ) : star v ⬝ᵥ ((c^2 • (1 : Rect n n)-Rᵀ*R)*ᵥv)
      = c^2*‖em v‖^2-‖em (R*ᵥv)‖^2 := by
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec,sq_dot]
  constructor
  · intro hp
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    have hh' := hp.dotProduct_mulVec_nonneg (WithLp.ofLp x)
    rw [hq] at hh'
    change ‖em (R*ᵥWithLp.ofLp x)‖ ≤ c*‖em (WithLp.ofLp x)‖
    nlinarith [norm_nonneg (em (R*ᵥWithLp.ofLp x)),mul_nonneg hc (norm_nonneg (em (WithLp.ofLp x)))]
  · intro hp
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
    intro v
    rw [hq]
    have hle := R.toEuclideanLin.toContinuousLinearMap.le_opNorm (em v)
    change ‖em (R*ᵥv)‖ ≤ specNorm R*‖em v‖ at hle
    have hle' := hle.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have hz := sq_le_sq' (by linarith [norm_nonneg (em (R*ᵥv)),mul_nonneg hc (norm_nonneg (em v))]) hle'
    nlinarith

private def kerM {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) := LinearMap.ker A.mulVecLin
private lemma mem_k {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ∈ kerM A ↔ A*ᵥv=0 := Iff.rfl

private lemma ker_avg {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) (ha : A.PosSemidef)
    (hb : B.PosSemidef) :
    kerM ((1/2:ℝ) • (A+B)) = kerM A ⊓ kerM B := by
  ext v
  simp only [Submodule.mem_inf,mem_k,Matrix.smul_mulVec,Matrix.add_mulVec]
  constructor
  · intro hh
    have hsum : A*ᵥv+B*ᵥv=0 := ((smul_eq_zero.mp hh).resolve_left (by norm_num))
    have hz := congrArg (fun u => star v ⬝ᵥ u) hsum
    simp only [dotProduct_add,dotProduct_zero] at hz
    have hna := ha.dotProduct_mulVec_nonneg v
    have hnb := hb.dotProduct_mulVec_nonneg v
    exact ⟨(ha.dotProduct_mulVec_zero_iff _).mp (by linarith),
      (hb.dotProduct_mulVec_zero_iff _).mp (by linarith)⟩
  · rintro ⟨he,hf⟩
    simp [he,hf]

private lemma slack_mid {m n : ℕ} (c : ℝ) (X M N : Rect m n) :
    slack c (X-(1/2:ℝ) • (M+N))=(1/2:ℝ) • (slack c (X-M)+slack c (X-N)) := by
  ext (i|i) (j|j) <;> simp [slack,Matrix.one_apply,Matrix.transpose_apply] <;> ring
private lemma slack_shift {m n : ℕ} (c : ℝ) (R H : Rect m n) (t : ℝ) :
    slack c (R+t • H)=slack c R + t • off H := by
  ext (i|i) (j|j) <;> simp [slack,off,Matrix.transpose_apply]
private lemma slack_sub {m n : ℕ} (c : ℝ) (R H : Rect m n) :
    slack c (R-H)=slack c R-off H := by
  ext (i|i) (j|j) <;> simp [slack,off,Matrix.transpose_apply]

private lemma common_kernel {m n : ℕ} (L : Submodule ℝ (Rect m n)) (X : Rect m n) (c : ℝ)
    (hc : 0 < c) (hmin : IsLeast ((fun M : Rect m n => specNorm (X-M)) '' (L : Set (Rect m n))) c) :
    ∃ M ∈ opt L X c,∀ N ∈ opt L X c,kerM (slack c (X-M)) ≤ kerM (slack c (X-N)) := by
  classical
  obtain ⟨M',hm',hv'⟩ := hmin.1
  let P (k : ℕ) := ∃ M ∈ opt L X c, Module.finrank ℝ (kerM (slack c (X-M)))=k
  have hex : ∃ k,P k := ⟨_,M',⟨hm',hv'⟩,rfl⟩
  obtain ⟨M,hm,hk⟩ := Nat.find_spec hex
  refine ⟨M,hm,?_⟩
  intro N hn
  let V := (1/2:ℝ) • (M+N)
  have hvL : V ∈ L := L.smul_mem _ (L.add_mem hm.1 hn.1)
  have ha := (ball_iff c hc.le (X-M)).2 hm.2.le
  have hb := (ball_iff c hc.le (X-N)).2 hn.2.le
  have hvp : (slack c (X-V)).PosSemidef := by rw [slack_mid];exact (ha.add hb).smul (by norm_num : (0:ℝ) ≤ 1/2)
  have hv : V ∈ opt L X c := ⟨hvL,le_antisymm ((ball_iff c hc.le _).1 hvp) (hmin.2 ⟨V,hvL,rfl⟩)⟩
  have hdim : Module.finrank ℝ (kerM (slack c (X-M))) ≤ Module.finrank ℝ (kerM (slack c (X-V))) := by
    rw [hk];exact Nat.find_min' hex ⟨V,hv,rfl⟩
  change _ ≤ Module.finrank ℝ (kerM (slack c (X- (1/2:ℝ) • (M+N)))) at hdim
  rw [slack_mid,ker_avg _ _ ha hb] at hdim
  have he := Submodule.eq_of_le_of_finrank_le inf_le_left hdim
  exact inf_eq_left.mp he

private lemma elim_zero {ι κ : Type} (a : ι → ℝ) (b : κ → ℝ) :
    Sum.elim a b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i), funext fun j => congrFun h (.inr j)⟩
  · rintro ⟨rfl,rfl⟩
    funext k;cases k <;> rfl
private lemma slack_ker {m n : ℕ} (c : ℝ) (R : Rect m n) (z : Fin m ⊕ Fin n → ℝ) :
    (slack c R)*ᵥz=0 ↔ z ∘ Sum.inl= -(R*ᵥ(z ∘ Sum.inr)) ∧ active R c (z ∘ Sum.inr) := by
  rw [slack,Matrix.fromBlocks_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,elim_zero]
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  change u+R*ᵥv=0 ∧ Rᵀ*ᵥu+c^2 • v=0 ↔ u= -(R*ᵥv) ∧ Rᵀ*ᵥ(R*ᵥv)=c^2 • v
  constructor
  · rintro ⟨h1,h2⟩
    have h' := eq_neg_of_add_eq_zero_left h1
    rw [h',Matrix.mulVec_neg] at h2
    exact ⟨h',neg_add_eq_zero.mp h2⟩
  · rintro ⟨h1,h2⟩
    rw [h1,Matrix.mulVec_neg,h2];simp
private lemma off_ker {m n : ℕ} (H : Rect m n) (z : Fin m ⊕ Fin n → ℝ) :
    (off H)*ᵥz=0 ↔ H*ᵥ(z ∘ Sum.inr)=0 ∧ Hᵀ*ᵥ(z ∘ Sum.inl)=0 := by
  rw [off,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,zero_add,add_zero,elim_zero]
private lemma dir_ker {m n : ℕ} (L : Submodule ℝ (Rect m n)) (c : ℝ) (R H : Rect m n) :
    H ∈ directions L R c ↔ H ∈ L ∧ kerM (slack c R) ≤ kerM (off H) := by
  constructor
  · rintro ⟨hL,ha⟩
    refine ⟨hL,?_⟩
    intro z hz
    obtain ⟨he,hv⟩ := (slack_ker c R z).1 hz
    obtain ⟨h1,h2⟩ := ha _ hv
    apply (off_ker H z).2
    exact ⟨h1, by rw [he,Matrix.mulVec_neg,h2,neg_zero]⟩
  · rintro ⟨hL,hk⟩
    refine ⟨hL,?_⟩
    intro v hv
    let z : Fin m ⊕ Fin n → ℝ := Sum.elim (-(R*ᵥv)) v
    have he : (slack c R)*ᵥz=0 := (slack_ker c R z).2 ⟨rfl,hv⟩
    have h' := (off_ker H z).1 (hk he)
    change H*ᵥv=0 ∧ Hᵀ*ᵥ(-(R*ᵥv))=0 at h'
    simpa only [Matrix.mulVec_neg,neg_eq_zero] using h'

private lemma span_eq_dirs {m n : ℕ} (L : Submodule ℝ (Rect m n)) (X M : Rect m n) (c : ℝ)
    (hc : 0 < c) (hmin : IsLeast ((fun M : Rect m n => specNorm (X-M)) '' (L : Set (Rect m n))) c)
    (hm : M ∈ opt L X c)
    (hk : ∀ N ∈ opt L X c,kerM (slack c (X-M)) ≤ kerM (slack c (X-N))) :
    Submodule.span ℝ ((fun N => N-M) '' opt L X c)=directions L (X-M) c := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨N,hn,rfl⟩
    apply (dir_ker _ _ _ _).2
    refine ⟨L.sub_mem hn.1 hm.1,?_⟩
    intro z hz
    have h1 : (slack c (X-N))*ᵥz=0 := hk N hn hz
    change (slack c (X-M))*ᵥz=0 at hz
    rw [show X-N=X-M-(N-M) by abel,slack_sub,Matrix.sub_mulVec,hz,zero_sub,neg_eq_zero] at h1
    exact h1
  · intro H hh
    obtain ⟨hL,hdir⟩ := (dir_ker _ _ _ _).1 hh
    have hA := (ball_iff c hc.le _).2 hm.2.le
    obtain ⟨t,ht,htA⟩ := dom_perturb _ _ hA (off_herm H) (fun _ he => hdir he)
    let N := M-t • H
    have hnL : N ∈ L := L.sub_mem hm.1 (L.smul_mem t hL)
    have hnpos : (slack c (X-N)).PosSemidef := by
      rw [show X-N=(X-M)+t • H by dsimp [N];abel,slack_shift]
      exact htA
    have hn : N ∈ opt L X c := ⟨hnL,le_antisymm ((ball_iff c hc.le _).1 hnpos) (hmin.2 ⟨N,hnL,rfl⟩)⟩
    let K := Submodule.span ℝ ((fun N => N-M) '' opt L X c)
    have hin : N-M ∈ K := Submodule.subset_span ⟨N,hn,rfl⟩
    have hneg : -(N-M) = t • H := by dsimp [N];abel
    have hsm := K.neg_mem hin
    rw [hneg] at hsm
    simpa only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using K.smul_mem t⁻¹ hsm

private lemma solution (m n : ℕ) (L : Submodule ℝ (Rect m n)) (X : Rect m n) (c : ℝ)
    (hc : 0<c) (hmin : IsLeast ((fun M : Rect m n => specNorm (X-M)) '' (L : Set (Rect m n))) c) :
    ∃ M₀ ∈ opt L X c,
      Submodule.span ℝ ((fun M => M-M₀) '' opt L X c) = directions L (X-M₀) c ∧
      ((∃! M, M ∈ opt L X c) ↔ directions L (X-M₀) c=⊥) ∧
      ∀ M ∈ opt L X c, ∀ v, active (X-M₀) c v →
        (X-M)*ᵥv=(X-M₀)*ᵥv ∧ (X-M)ᵀ*ᵥ((X-M₀)*ᵥv)=c^2 • v := by
  obtain ⟨M₀,hm,hk⟩ := common_kernel L X c hc hmin
  have he := span_eq_dirs L X M₀ c hc hmin hm hk
  have hd {M} (hM : M ∈ opt L X c) : M-M₀ ∈ directions L (X-M₀) c := by
    rw [← he];exact Submodule.subset_span ⟨M,hM,rfl⟩
  refine ⟨M₀,hm,he,⟨?_,?_⟩,?_⟩
  · intro hu
    rw [← he]
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨M,hM,rfl⟩
    simp [hu.unique hM hm]
  · intro h
    refine ⟨M₀,hm,?_⟩
    intro M hM
    have hy := hd hM
    rw [h,Submodule.mem_bot] at hy
    exact sub_eq_zero.mp hy
  · intro M hM v hv
    obtain ⟨h1,h2⟩ := (hd hM).2 v hv
    change (X-M₀)ᵀ*ᵥ((X-M₀)*ᵥv)=c^2 • v at hv
    have hr : X-M=(X-M₀)-(M-M₀) := by abel
    constructor
    · rw [hr,Matrix.sub_mulVec,h1,sub_zero]
    · calc
        _ = (X-M₀)ᵀ*ᵥ((X-M₀)*ᵥv) - (M-M₀)ᵀ*ᵥ((X-M₀)*ᵥv) := by
          rw [hr,Matrix.transpose_sub,Matrix.sub_mulVec]
        _ = _ := by rw [h2,sub_zero,hv]

end OMA.S_mo_332636
theorem OMA.solution : type_of% @OMA.S_mo_332636.main := OMA.S_mo_332636.solution
