import OMAStatements.S_mo_356828

namespace OMA.S_mo_356828
open Matrix Finset Filter
open scoped Topology

private def grad {n : ℕ} (A : Mat n) (i : Fin n) (x : Vec n) : Vec n :=
  (2:ℝ) • (A *ᵥ x) - A i

private lemma mirror {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (u v : Vec n) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_comm (A *ᵥ u) v]
  simpa only [(Matrix.isHermitian_iff_isSymm.mp ha.1).eq] using A.dotProduct_transpose_mulVec u v

private lemma grad_dot {n : ℕ} (A : Mat n) (i : Fin n) (x : Vec n) :
    x ⬝ᵥ grad A i x = 2*energy A x - (A *ᵥ x) i := by
  rw [grad,dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm x (A i)]
  rfl

private lemma expansion {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (i : Fin n) (x d : Vec n) (s : ℝ) :
    value A i (x+s • d) = value A i x + s*(d ⬝ᵥ grad A i x) + s^2*energy A d := by
  simp only [value,energy,grad,Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  rw [mirror A ha x d,dotProduct_comm (A *ᵥ x) d,dotProduct_comm d (A i)]
  change _ = 1 - (A *ᵥ x) i + x ⬝ᵥ (A *ᵥ x) + s*(2*(d ⬝ᵥ (A *ᵥ x))-(A *ᵥ d) i) + _
  ring

private lemma segment_eq {n : ℕ} (x y : Vec n) (s : ℝ) :
    x+s • (y-x) = (1-s) • x + s • y := by
  ext j
  simp [smul_eq_mul]
  ring

private lemma value_cont {n : ℕ} (A : Mat n) (i : Fin n) : Continuous (value A i) := by
  unfold value energy
  fun_prop

private lemma closed_of_positive {n : ℕ} (A : Mat n) (i : Fin n)
    (h : ∀ x, interiorWeights x → 0 < value A i x) {x : Vec n} (hx : x ∈ stdSimplex ℝ (Fin n)) :
    0 ≤ value A i x := by
  let u : Vec n := fun _ => (n:ℝ)⁻¹
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : interiorWeights u := by
    constructor
    · intro j; exact inv_pos.mpr hnr
    · simp [u,hnr.ne']
  let g (s : ℝ) := (1-s) • x + s • u
  have h0 : g 0 = x := by simp [g]
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hf := (value_cont A i).continuousAt.tendsto.comp (hc.continuousAt (x := 0)).tendsto
  rw [h0] at hf
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hf.mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[>] (0:ℝ)) _)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
  apply (h (g s) ?_).le
  constructor
  · intro j
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (hx.1 j))
      (mul_pos hs.1 (hu.1 j))
  · have hm := (convex_stdSimplex ℝ (Fin n)) hx (show u∈stdSimplex ℝ (Fin n) from
        ⟨fun j => (hu.1 j).le,hu.2⟩) (sub_nonneg.mpr hs.2.le) hs.1.le (show 1-s+s=1 by ring)
    exact hm.2

private lemma stationary {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (i : Fin n)
    {x : Vec n} (hx : x∈stdSimplex ℝ (Fin n)) (hm : ∀ y ∈ stdSimplex ℝ (Fin n), value A i x ≤ value A i y) :
    ∀ j, x ⬝ᵥ grad A i x ≤ grad A i x j := by
  intro j
  let e : Vec n := Pi.single j 1
  let d := e-x
  have hc : Continuous (fun s : ℝ => d ⬝ᵥ grad A i x + s*energy A d) := by fun_prop
  have hg : 0 ≤ d ⬝ᵥ grad A i x + 0*energy A d := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ((hc.continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
    have hmem : x+s • d ∈ stdSimplex ℝ (Fin n) := by
      rw [show d=e-x from rfl,segment_eq]
      exact (convex_stdSimplex ℝ (Fin n)) hx (single_mem_stdSimplex ℝ j)
        (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
    have hh := hm _ hmem
    rw [expansion A ha] at hh
    exact nonneg_of_mul_nonneg_right (a := s) (by nlinarith :
      0 ≤ s*(d ⬝ᵥ grad A i x + s*energy A d)) hs.1
  simpa [d,e,sub_dotProduct] using hg

private lemma weighted_le {n : ℕ} {x : Vec n} (hx : x ∈ stdSimplex ℝ (Fin n))
    (u : Vec n) (s : ℝ) (h : ∀ j, s ≤ u j) : s ≤ x ⬝ᵥ u := by
  calc
    s = ∑ j, x j*s := by rw [← Finset.sum_mul,hx.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hx.1 j)

private lemma support_eq {n : ℕ} {x : Vec n} (hx : x ∈ stdSimplex ℝ (Fin n)) (u : Vec n)
    (h : ∀ j, x ⬝ᵥ u ≤ u j) (j : Fin n) (hj : 0 < x j) : u j = x ⬝ᵥ u := by
  have hzero : ∑ k, x k*(u k - x ⬝ᵥ u) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hx.2,one_mul]
    exact sub_self _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hx.1 k) (sub_nonneg.mpr (h k)))).mp
    hzero j (Finset.mem_univ j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hj.ne')

private lemma face_value {n : ℕ} (A : Mat n) (i : Fin n) {x : Vec n} (hs : ∑ j, x j=1)
    (s : ℝ) (hg : ∀ j, x j ≠ 0 → grad A i x j = s) :
    2*value A i x = 2 + s - (A *ᵥ x) i := by
  have hh : x ⬝ᵥ grad A i x = s := by
    calc
      _ = ∑ j, x j*s := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : x j=0
        · simp [h]
        · rw [hg j h]
      _ = s := by rw [← Finset.sum_mul,hs,one_mul]
  rw [grad_dot] at hh
  unfold value
  linarith

private lemma min_exists {n : ℕ} (A : Mat n) (i : Fin n) :
    ∃ x ∈ stdSimplex ℝ (Fin n), ∀ y ∈ stdSimplex ℝ (Fin n), value A i x ≤ value A i y := by
  obtain ⟨x,hx,hm⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn
    ⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩ (value_cont A i).continuousOn
  exact ⟨x,hx,isMinOn_iff.mp hm⟩

private lemma cert_iff {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (i : Fin n) :
    (∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x) ↔ certificate A i := by
  constructor
  · intro h
    obtain ⟨x,hx,hm⟩ := min_exists A i
    refine ⟨x,energy A x,le_rfl,fun j => ?_⟩
    have hg := stationary A ha i hx hm j
    rw [grad_dot] at hg
    change 2*energy A x-(A *ᵥ x) i ≤ 2*(A *ᵥ x) j-A i j at hg
    have hv := h x hx
    unfold value at hv
    linarith
  · rintro ⟨y,t,hy,ht⟩ x hx
    have ht' (j : Fin n) : t-1 ≤ grad A i y j := by
      change t-1 ≤ 2*(A *ᵥ y) j-A i j
      linarith [ht j]
    have hw := weighted_le hx (grad A i y) (t-1) ht'
    have he := expansion A ha i y (x-y) 1
    rw [one_smul,add_sub_cancel,one_mul,one_pow,one_mul,sub_dotProduct,grad_dot] at he
    have hz : 0 ≤ energy A (x-y) := by simpa [energy] using ha.dotProduct_mulVec_nonneg (x-y)
    unfold value at he ⊢
    linarith

private lemma main_cert {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (i : Fin n) :
    (∀ x, interiorWeights x → 0 < value A i x) ↔ certificate A i ∧ ¬ interiorContact A i := by
  constructor
  · intro h
    refine ⟨(cert_iff A ha i).mp (fun _ hx => closed_of_positive A i h hx),?_⟩
    rintro ⟨x,s,hx,hg,hv⟩
    have he := face_value A i hx.2 s (fun j _ => hg j)
    linarith [h x hx]
  · rintro ⟨cert,nc⟩ x hx
    have hnn := (cert_iff A ha i).mpr cert
    have hs : x ∈ stdSimplex ℝ (Fin n) := ⟨fun j => (hx.1 j).le,hx.2⟩
    refine (hnn x hs).lt_of_ne' ?_
    intro he
    have hm (y : Vec n) (hy : y ∈ stdSimplex ℝ (Fin n)) : value A i x ≤ value A i y := he ▸ hnn y hy
    let s := x ⬝ᵥ grad A i x
    have hstat (j : Fin n) : grad A i x j = s :=
      support_eq hs _ (stationary A ha i hs hm) j (hx.1 j)
    have hv := face_value A i hx.2 s (fun j _ => hstat j)
    exact nc ⟨x,s,hx,hstat,by linarith⟩

private lemma main_faces {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (i : Fin n) :
    (∀ x, interiorWeights x → 0 < value A i x) ↔ ∀ T, ¬ badFace A i T := by
  constructor
  · intro h T
    rintro ⟨x,s,h1,hpos,hzero,hg,hv⟩
    have hx : x ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun j => ?_,h1⟩
      by_cases hj : j∈T
      · exact (hpos j hj).le
      · simp [hzero j hj]
    have he := face_value A i h1 s (fun j hj => hg j (by by_contra h; exact hj (hzero j h)))
    rcases hv with hv | ⟨rfl,hv⟩
    · linarith [closed_of_positive A i h hx]
    · linarith [h x ⟨fun j => hpos j (Finset.mem_univ j),h1⟩]
  · intro h x hx
    have hs : x ∈ stdSimplex ℝ (Fin n) := ⟨fun j => (hx.1 j).le,hx.2⟩
    obtain ⟨y,hy,hm⟩ := min_exists A i
    by_contra! hxv
    have hyx := hm x hs
    let sy := y ⬝ᵥ grad A i y
    have hgy (j : Fin n) (hj : 0 < y j) : grad A i y j = sy :=
      support_eq hy _ (stationary A ha i hy hm) j hj
    by_cases hneg : value A i y < 0
    · let T := Finset.univ.filter (fun j => 0 < y j)
      have hT (j : Fin n) : j∈T ↔ 0 < y j := by simp [T]
      have he := face_value A i hy.2 sy (fun j hj => hgy j ((hy.1 j).lt_of_ne' hj))
      exact h T ⟨y,sy,hy.2,fun j hj => (hT j).mp hj,
        fun j hj => le_antisymm (le_of_not_gt (fun hh => hj ((hT j).mpr hh))) (hy.1 j),
        fun j hj => hgy j ((hT j).mp hj),Or.inl (by linarith)⟩
    · have hv : value A i x = value A i y := by linarith
      have hm' (z : Vec n) (hz : z ∈ stdSimplex ℝ (Fin n)) : value A i x ≤ value A i z :=
        hv.trans_le (hm z hz)
      let sx := x ⬝ᵥ grad A i x
      have hg (j : Fin n) : grad A i x j = sx := support_eq hs _ (stationary A ha i hs hm') j (hx.1 j)
      have he := face_value A i hx.2 sx (fun j _ => hg j)
      exact h univ ⟨x,sx,hx.2,fun j _ => hx.1 j,fun j hj => (hj (mem_univ j)).elim,
        fun j _ => hg j,Or.inr ⟨rfl,by linarith⟩⟩

private lemma diagonal_bound {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (i : Fin n) (x : Vec n) :
    4-A i i ≤ 4*value A i x := by
  let e : Vec n := Pi.single i 1
  have hnn : 0 ≤ energy A ((2:ℝ) • x - e) := by
    simpa [energy] using ha.dotProduct_mulVec_nonneg ((2:ℝ) • x - e)
  simp only [energy,Matrix.mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul] at hnn
  rw [mirror A ha x e,dotProduct_comm (A *ᵥ x) e] at hnn
  simp [e] at hnn
  unfold value energy
  linarith

private lemma sharp (d : ℝ) :
    (∀ (n : ℕ) (A : Mat n), A.PosSemidef → (∀ i, A i i ≤ d) →
      ∀ (i : Fin n) (x : Vec n), interiorWeights x → 0 < value A i x) ↔ d < 4 := by
  constructor
  · intro h
    by_contra! hd
    let A : Mat 2 := Matrix.diagonal ![4,0]
    let x : Vec 2 := ![1/2,1/2]
    have ha : A.PosSemidef := Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
    have hd' (i : Fin 2) : A i i ≤ d := by
      fin_cases i <;> simp [A] <;> linarith
    have hx : interiorWeights x := by
      constructor
      · intro j; fin_cases j <;> norm_num [x]
      · norm_num [x,Fin.sum_univ_two]
    have hv := h 2 A ha hd' 0 x hx
    norm_num [A,x,value,energy,Matrix.mulVec,Matrix.diagonal,dotProduct,Fin.sum_univ_two] at hv
  · intro hd n A ha hdiag i x _
    linarith [diagonal_bound A ha i x,hdiag i]

private lemma border_quad {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (y : Vec n) (t s : ℝ) (d : Vec n) :
    let u := Sum.elim (fun _ : Unit => s) d
    u ⬝ᵥ (bordered A y t *ᵥ u) = (t-energy A y)*s^2 + energy A (d+s • y) := by
  dsimp only
  rw [bordered,Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,sumElim_dotProduct_sumElim,dotProduct_add]
  have h1 : (Matrix.of (fun _ _ : Unit => t) *ᵥ (fun _ : Unit => s)) = fun _ : Unit => t*s := by
    ext; simp [mulVec,dotProduct]
  have h2 : (Matrix.of (fun (_ : Unit) j => (A *ᵥ y) j) *ᵥ d) = fun _ : Unit => (A *ᵥ y) ⬝ᵥ d := rfl
  have h3 : (Matrix.of (fun j (_ : Unit) => (A *ᵥ y) j) *ᵥ (fun _ : Unit => s)) = s • (A *ᵥ y) := by
    ext; simp [mulVec,dotProduct,mul_comm]
  rw [h1,h2,h3]
  simp only [energy,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  rw [mirror A ha y d,dotProduct_comm (A *ᵥ y) d]
  simp only [dotProduct,Fintype.sum_unique]
  ring

private lemma border_iff {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (y : Vec n) (t : ℝ) :
    (bordered A y t).PosSemidef ↔ energy A y ≤ t := by
  constructor
  · intro h
    have z := h.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Unit => (1:ℝ)) (-y))
    simp only [star_trivial] at z
    rw [border_quad A ha y t 1 (-y)] at z
    simpa [energy] using z
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (Matrix.isHermitian_fromBlocks_iff).mpr ⟨by ext i j; rfl,by ext i j; rfl,by ext i j; rfl,ha.1⟩
    · intro u
      let s := u (Sum.inl ())
      let d := u ∘ Sum.inr
      have he : u = Sum.elim (fun _ : Unit => s) d := by ext (j | j) <;> rfl
      have hq : 0 ≤ energy A (d+s • y) := by
        simpa [energy] using ha.dotProduct_mulVec_nonneg (d+s • y)
      simp only [star_trivial]
      rw [he,border_quad A ha y t s d]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg s)) hq

private lemma lmi_iff {n : ℕ} (A : Mat n) (ha : A.PosSemidef) (i : Fin n) :
    lmiTest A i ↔ certificate A i := by
  unfold lmiTest certificate
  simp only [border_iff A ha]

end OMA.S_mo_356828
open OMA.S_mo_356828 in
theorem OMA.solution : type_of% @OMA.S_mo_356828.main := by
  refine ⟨?_,sharp⟩
  intro n A ha i
  rw [lmi_iff A ha i]
  exact ⟨cert_iff A ha i,main_cert A ha i,main_faces A ha i,diagonal_bound A ha i⟩
