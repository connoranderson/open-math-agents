import OMAStatements.S_mo_428655
namespace OMA.S_mo_428655
open Matrix Finset
private lemma cast_det {n : ℕ} (A : Mat n) : (realify A).det=(A.det:ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

private def pair (a b : ℤ) : Mat 2 := !![a,0;0,b]
private lemma pair_symmetric (a b : ℤ) : (pair a b).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j;fin_cases i <;> fin_cases j <;> rfl

private lemma negative_pair (a b : ℤ) (h : a<0 ∨ b<0) : hasNegative (pair a b) := by
  rcases h with h|h
  · refine ⟨(a:ℝ),by exact_mod_cast h,![1,0],?_,?_⟩
    · intro he;have := congrFun he (0 : Fin 2);norm_num at this
    · ext i;fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,pair,realify]
  · refine ⟨(b:ℝ),by exact_mod_cast h,![0,1],?_,?_⟩
    · intro he;have := congrFun he (1 : Fin 2);norm_num at this
    · ext i;fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,pair,realify]

private lemma singular_witness : ∃ A : Mat 2, A.IsSymm ∧ hasNegative A ∧ A.det=0 ∧
    ∀ (m : ℕ) (B : Mat m),¬works A B := by
  have h : (pair (-1) 0).det=0 := by simp [pair,Matrix.det_fin_two]
  refine ⟨pair (-1) 0,pair_symmetric _ _,negative_pair _ _ (by decide),h,?_⟩
  rintro m B ⟨hB,hd⟩
  rw [h,zero_dvd_iff] at hd
  have hp := hB.det_pos
  rw [cast_det,hd] at hp
  norm_num at hp

private lemma det_congr {m : ℕ} (C D : Mat m) (k : ℕ) (h : (k:ℤ) ∣ (C+(k:ℤ) • D).det) :
    (k:ℤ) ∣ C.det := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  let f := Int.castRingHom (ZMod k)
  have he : (C+(k:ℤ) • D).map f = C.map f := by
    ext i j
    change (((C i j+(k:ℤ)*D i j):ℤ):ZMod k)=_
    simp [f]
  change f _=0 at h ⊢
  rw [f.map_det] at h ⊢
  change ((C+(k:ℤ) • D).map f).det=0 at h
  change (C.map f).det=0
  rwa [he] at h

private lemma imposs {m : ℕ} (C D : Mat m) :
    ¬∀ t : ℤ,t≠0 → (realify (C+t • D)).PosDef ∧ -(t^2) ∣ (C+t • D).det := by
  intro all
  have h1 := (all 1 one_ne_zero).1
  have h2 := (all (-1) (by decide)).1
  have pp := (h1.add h2).smul (by norm_num : (0:ℝ)<1/2)
  have he : (1/2:ℝ) • (realify (C+(1:ℤ) • D)+realify (C+(-1:ℤ) • D))=realify C := by
    ext i j
    simp [realify,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he] at pp
  have hc : C.det≠0 := by
    intro hz
    have hp := pp.det_pos
    rw [cast_det,hz] at hp
    norm_num at hp
  let k := C.det.natAbs+1
  have hk : (k:ℤ)≠0 := by dsimp [k];positivity
  have hd := (all k hk).2
  have hdiv : (k:ℤ) ∣ -(k:ℤ)^2 := ⟨-(k:ℤ),by ring⟩
  have hle := Int.natAbs_le_of_dvd_ne_zero (det_congr C D k (hdiv.trans hd)) hc
  rw [Int.natAbs_natCast] at hle
  omega

private lemma affine (m : ℕ) (C : Mat m) (L : Mat 2 →ₗ[ℤ] Mat m) :
    ∃ A : Mat 2, A.IsSymm ∧ hasNegative A ∧ hasNegative (-A) ∧ A.det≠0 ∧ ¬works A (C+L A) := by
  let D := pair 1 (-1)
  have hh := imposs C (L D)
  push Not at hh
  obtain ⟨t,ht,hbad⟩ := hh
  have hD : t • D=pair t (-t) := by ext i j;fin_cases i <;> fin_cases j <;> simp [D,pair,Matrix.smul_apply]
  have hneg : -(pair t (-t))=pair (-t) t := by ext i j;fin_cases i <;> fin_cases j <;> simp [pair]
  have hdet : (pair t (-t)).det= -(t^2) := by simp [pair,Matrix.det_fin_two];ring
  refine ⟨pair t (-t),pair_symmetric _ _,negative_pair _ _ (by omega),hneg ▸ ?_,?_,?_⟩
  · exact negative_pair _ _ (by omega)
  · rw [hdet];exact neg_ne_zero.mpr (pow_ne_zero _ ht)
  · rw [←hD,L.map_smul]
    intro h
    have hd := h.2
    rw [hD,hdet] at hd
    exact hbad h.1 hd

private lemma quadratic {n : ℕ} (A : Mat n) (h : A.det≠0) : works A (Aᵀ*A) ∧ (Aᵀ*A).det=A.det^2 := by
  have hd : (Aᵀ*A).det=A.det^2 := by rw [Matrix.det_mul,Matrix.det_transpose,sq]
  refine ⟨⟨?_,hd ▸ ⟨A.det,by ring⟩⟩,hd⟩
  have hi : IsUnit (realify A) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [cast_det,isUnit_iff_ne_zero];exact_mod_cast h)
  have hp := Matrix.PosDef.conjTranspose_mul_self (realify A) (Matrix.mulVec_injective_iff_isUnit.2 hi)
  change ((Aᵀ*A).map (Int.castRingHom ℝ)).PosDef
  rw [Matrix.map_mul (f:=Int.castRingHom ℝ)]
  simpa only [realify,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_map] using hp

end OMA.S_mo_428655
theorem OMA.solution : type_of% @OMA.S_mo_428655.main :=
  ⟨OMA.S_mo_428655.singular_witness,OMA.S_mo_428655.affine,fun _ => OMA.S_mo_428655.quadratic⟩
