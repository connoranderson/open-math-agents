import OMAStatements.S_mo_492751

namespace OMA.S_mo_492751
open Matrix Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Matrix Finset Polynomial
/-- The top coefficient of the principal-minor generating polynomial.
The determinant argument follows the public OAI.Problem336.CauchyBinet lemmas. -/
private lemma top_coeff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (Matrix.det (1 + (X : ℝ[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hs : (Finset.univ : Finset n).powersetCard (Fintype.card n) = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and,Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hs,Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i,mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M

private lemma cauchy_binet {n N : ℕ} (A : Mat n N) (B : Mat N n) :
    (A*B).det = ∑ T ∈ (univ : Finset (Fin N)).powersetCard n,
      ((B*A).submatrix (fun j : T => j.val) (fun j : T => j.val)).det := by
  have h : (1+(X:ℝ[X]) • (A*B).map C).det = (1+(X:ℝ[X]) • (B*A).map C).det := by
    simpa only [Matrix.smul_mul,Matrix.mul_smul,← Matrix.map_mul] using
      Matrix.det_one_add_mul_comm ((X:ℝ[X]) • A.map C) (B.map C)
  rw [← top_coeff (A*B),h,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Fintype.card_fin]

private noncomputable def mass {n N : ℕ} (A : Mat n N) (T : Finset (Fin N)) : ℝ :=
  ((Aᵀ*A).submatrix (fun j : T => j.val) (fun j : T => j.val)).det

private lemma gram_det {n N : ℕ} (A : Mat n N) (S : Finset (Fin N)) :
    (gram A S).det = ∑ T ∈ S.powersetCard n, mass A T := by
  classical
  let I := (univ : Finset (Fin N)).powersetCard n
  have filter : I.filter (· ⊆ S) = S.powersetCard n := by
    ext U; simp [I,and_comm]
  rw [gram,cauchy_binet,← filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  let w (j : Fin N) : ℝ := if j∈S then 1 else 0
  have equiv : ((diagonal w * Aᵀ * A).submatrix (fun j : T => j.val) (fun j : T => j.val)) =
      diagonal (fun j : T => w j.val) * ((Aᵀ * A).submatrix (fun j : T => j.val) (fun j : T => j.val)) := by
    ext j k
    simp [Matrix.mul_assoc]
  change ((diagonal w*Aᵀ*A).submatrix _ _).det = _
  rw [equiv,Matrix.det_mul,Matrix.det_diagonal]
  by_cases h : T⊆S
  · have hw (j : T) : w j.val = 1 := if_pos (h j.property)
    simp [h,hw,mass]
  · obtain ⟨j,hj,hjs⟩ := Finset.not_subset.mp h
    have hz : ∏ k : T, w k.val = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨j,hj⟩ : T)) (if_neg hjs)
    rw [hz,zero_mul,if_neg h]

private lemma sum_successor {N r : ℕ} (f : Finset (Fin N) → ℝ) :
    (∑ S ∈ (univ : Finset (Fin N)).powersetCard (r+1), ∑ T ∈ S.powersetCard r, f T) =
      ((N-r : ℕ) : ℝ) * ∑ T ∈ (univ : Finset (Fin N)).powersetCard r, f T := by
  classical
  let I := (univ : Finset (Fin N)).powersetCard r
  let J := (univ : Finset (Fin N)).powersetCard (r+1)
  have filter (S : Finset (Fin N)) : I.filter (· ⊆ S) = S.powersetCard r := by
    ext T; simp [I,and_comm]
  simp_rw [← filter,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hc := (Finset.mem_powersetCard.mp hT).2
  rw [← Finset.sum_filter]
  simp [Finset.card_filter_powersetCard_subset T univ (r+1) (Finset.subset_univ T)
    (show T.card ≤ r+1 by omega),hc]

private lemma mass_nonneg {n N : ℕ} (A : Mat n N) (T : Finset (Fin N)) : 0 ≤ mass A T := by
  have h : (Aᵀ*A).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self A
  exact (h.submatrix (fun j : T => j.val)).det_nonneg

private lemma gram_psd {n N : ℕ} (A : Mat n N) (S : Finset (Fin N)) : (gram A S).PosSemidef := by
  have h : (diagonal (fun j : Fin N => if j∈S then (1:ℝ) else 0)).PosSemidef :=
    Matrix.PosSemidef.diagonal (by intro j; change (0:ℝ) ≤ if j∈S then 1 else 0; split <;> norm_num)
  simpa [gram,Matrix.mul_assoc] using h.mul_mul_conjTranspose_same A

private def tails {n N : ℕ} (A : Mat (n+1) N) : Mat n N := A.submatrix Fin.succ id

private lemma tail_gram {n N : ℕ} (A : Mat (n+1) N) (S : Finset (Fin N)) :
    (gram A S).submatrix Fin.succ Fin.succ = gram (tails A) S := by
  ext i j
  simp [gram,tails,Matrix.mul_apply]

private lemma inverse_entry {n N : ℕ} (A : Mat (n+1) N) (S : Finset (Fin N)) :
    (gram A S)⁻¹ 0 0 = (gram (tails A) S).det / (gram A S).det := by
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [tail_gram,div_eq_mul_inv,mul_comm]

private lemma det_sum {n N : ℕ} (A : Mat n N) :
    (∑ S ∈ (univ : Finset (Fin N)).powersetCard n, (gram A S).det) = (gram A univ).det := by
  rw [gram_det A univ]
  apply Finset.sum_congr rfl
  intro S hS
  have hh : S.powersetCard n = {S} := (mem_powersetCard.mp hS).2 ▸ Finset.powersetCard_self S
  rw [gram_det,hh,Finset.sum_singleton]

private lemma cofactor_sum {n N : ℕ} (A : Mat n N) :
    (∑ S ∈ (univ : Finset (Fin N)).powersetCard (n+1), (gram A S).det) =
      ((N-n : ℕ):ℝ) * (gram A univ).det := by
  simp only [gram_det]
  exact sum_successor (mass A)

private lemma good_ratio {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i) (hs : 0 < ∑ i ∈ I, b i) :
    ∃ j ∈ I, 0 < b j ∧ a j/b j ≤ (∑ i ∈ I, a i)/(∑ i ∈ I,b i) := by
  by_contra! hz
  let c := (∑ i ∈ I, a i)/(∑ i ∈ I,b i)
  obtain ⟨j,hj,hpos⟩ := (Finset.sum_pos_iff_of_nonneg hb).mp hs
  have lt (i : ι) (hi : i ∈ I) (hp : 0 < b i) : c*b i < a i := (lt_div_iff₀ hp).mp (hz i hi hp)
  have hh : ∀ i ∈ I, c*b i ≤ a i := by
    intro i hi
    rcases (hb i hi).eq_or_lt with he | hp
    · simpa [← he] using ha i hi
    · exact (lt i hi hp).le
  have hsum := Finset.sum_lt_sum hh ⟨j,hj,lt j hj hpos⟩
  rw [← Finset.mul_sum,show c*(∑ i ∈ I,b i)=(∑ i ∈ I,a i) from div_mul_cancel₀ _ hs.ne'] at hsum
  exact hsum.false

private lemma sampling_upper {n N : ℕ} (A : Mat (n+1) N) (h : 0 < (gram A univ).det) :
    bestCost A (Pi.single 0 1) ≤
      ENNReal.ofReal (((n+1:ℕ):ℝ) * (N-n:ℕ) * ((gram A univ)⁻¹ 0 0)) := by
  let I := (univ : Finset (Fin N)).powersetCard (n+1)
  have hs : 0 < ∑ S ∈ I,(gram A S).det := (det_sum A).symm ▸ h
  obtain ⟨S,hS,hp,hr⟩ := good_ratio I (fun T => (gram (tails A) T).det) (fun T => (gram A T).det)
    (fun i _ => (gram_psd _ _).det_nonneg) (fun i _ => (gram_psd _ _).det_nonneg) hs
  have he : S.card=n+1 := (mem_powersetCard.mp hS).2
  refine (iInf_le _ (⟨S,he⟩ : {T : Finset (Fin N) // T.card=n+1})).trans ?_
  change subsetCost A (Pi.single 0 1) S ≤ _
  rw [subsetCost,if_neg hp.ne']
  simp only [Matrix.mulVec_single_one,single_one_dotProduct,Matrix.col_apply,inverse_entry]
  apply ENNReal.ofReal_le_ofReal
  rw [show (∑ T ∈ I, (fun T => (gram _ T).det) T) = _ from cofactor_sum (tails A),
    show (∑ T ∈ I,(fun T => (gram A T).det) T) = _ from det_sum A] at hr
  convert mul_le_mul_of_nonneg_left hr (show 0 ≤ ((n+1:ℕ):ℝ) by positivity) using 1 <;> first | rfl | ring

open Matrix Finset
private noncomputable def quad {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (x : ι → ℝ) := x ⬝ᵥ (G *ᵥ x)

private lemma inverse_variational {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (hR : R.PosDef) (v : ι → ℝ) :
    (∀ y, 2 * (v ⬝ᵥ y) - quad R y ≤ quad R⁻¹ v) ∧
    2 * (v ⬝ᵥ (R⁻¹ *ᵥ v)) - quad R (R⁻¹ *ᵥ v) = quad R⁻¹ v := by
  let y := R⁻¹ *ᵥ v
  have ray : R *ᵥ y = v := by
    rw [show y = R⁻¹ *ᵥ v from rfl,mulVec_mulVec,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hR.isUnit),one_mulVec]
  have hsym : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp hR.1
  constructor
  · intro z
    have h := hR.posSemidef.dotProduct_mulVec_nonneg (z-y)
    have hcross : y ⬝ᵥ (R *ᵥ z) = z ⬝ᵥ v := by simpa [hsym,ray] using R.dotProduct_transpose_mulVec y z
    simp only [star_trivial,mulVec_sub,sub_dotProduct,dotProduct_sub,ray,hcross] at h
    have hym : quad R⁻¹ v = y ⬝ᵥ v := dotProduct_comm _ _
    rw [hym,dotProduct_comm v z,quad]
    linarith
  · change 2 * (v ⬝ᵥ y) - y ⬝ᵥ (R *ᵥ y) = v ⬝ᵥ y
    rw [ray,dotProduct_comm y v]
    ring

private lemma full_gram {n N : ℕ} (A : Mat n N) : gram A univ = A*Aᵀ := by
  simp [gram,Matrix.diagonal_one]

private lemma difference_psd {n N : ℕ} (A : Mat n N) (S : Finset (Fin N)) :
    (gram A univ - gram A S).PosSemidef := by
  have he : gram A univ - gram A S = gram A Sᶜ := by
    let W (T : Finset (Fin N)) := diagonal (fun j : Fin N => if j∈T then (1:ℝ) else 0)
    have hd : W univ - W S = W Sᶜ := by
      rw [show W univ-W S=diagonal ((fun j : Fin N => if j∈univ then (1:ℝ) else 0) -
        (fun j : Fin N => if j∈S then (1:ℝ) else 0)) from Matrix.diagonal_sub _ _]
      congr 1
      ext j
      by_cases h : j∈S <;> simp [h]
    change A*(W univ*Aᵀ) - A*(W S*Aᵀ) = A*(W Sᶜ*Aᵀ)
    rw [← Matrix.mul_sub,← Matrix.sub_mul,hd]
  rw [he]
  exact gram_psd _ _

private lemma sampling_lower {n N : ℕ} (A : Mat n N) (u : Vec n) (h : 0 < (gram A univ).det) :
    ENNReal.ofReal ((n:ℝ)*quad (gram A univ)⁻¹ u) ≤ bestCost A u := by
  apply le_iInf
  intro S
  rw [subsetCost]
  split_ifs with hS
  · exact le_top
  · have hp := (gram_psd A univ).posDef_iff_det_ne_zero.mpr h.ne'
    have hpS := (gram_psd A S.val).posDef_iff_det_ne_zero.mpr hS
    let y := (gram A univ)⁻¹ *ᵥ u
    have hd := (difference_psd A S.val).dotProduct_mulVec_nonneg y
    simp only [star_trivial,sub_mulVec,dotProduct_sub] at hd
    have hu := (inverse_variational _ hp u).2
    have hs := (inverse_variational _ hpS u).1 y
    change 2*(u ⬝ᵥ y) - quad (gram A univ) y = _ at hu
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    change quad (gram A univ)⁻¹ u ≤ quad (gram A S.val)⁻¹ u
    unfold quad at *
    linarith

open Set Filter
open scoped Topology ENNReal

private noncomputable def sumSq {d : ℕ} (x : Vec d) := ∑ i, (x i)^2

private lemma gauss_tilt (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ, Real.exp ((1-t)*x^2/2) ∂(gaussianReal 0 1)) = (Real.sqrt t)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have h (x : ℝ) : gaussianPDFReal 0 1 x * Real.exp ((1-t)*x^2/2) =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(t/2)*x^2) := by
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
    congr 2
    ring
  simp only [smul_eq_mul,h,integral_const_mul,integral_gaussian]
  rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_div ht.le,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hpi := Real.sqrt_pos.2 Real.pi_pos
  have htwo := Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num)
  have ht' := Real.sqrt_pos.2 ht
  field_simp

private lemma tilt_sum (d : ℕ) (t : ℝ) (ht : 1 < t) :
    (∫ x : Vec d, Real.exp ((1-t)*sumSq x/2) ∂normalLaw d) = t^(-(d:ℝ)/2) := by
  have h (x : Vec d) : Real.exp ((1-t)*sumSq x/2) = ∏ j, Real.exp ((1-t)*(x j)^2/2) := by
    rw [← Real.exp_sum]
    congr 1
    simp [sumSq,Finset.mul_sum,Finset.sum_div]
  simp only [h,normalLaw]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp ((1-t)*x^2/2)),
    gauss_tilt t (by linarith),Fintype.card_fin]
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg (by linarith : 0 ≤ t),← Real.rpow_natCast,
    ← Real.rpow_mul (by linarith : 0 ≤ t)]
  congr 1
  ring

private lemma kernel_lintegral (q : ℝ) (hq : 0 ≤ q) :
    (∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (Real.exp ((1-t)*q/2)/2)) = (ENNReal.ofReal q)⁻¹ := by
  rcases hq.eq_or_lt with rfl | hp
  · simp
  · let a := -q/2
    have ha : a < 0 := by dsimp [a]; linarith
    have h (t : ℝ) : Real.exp ((1-t)*q/2)/2 = (Real.exp (q/2)/2)*Real.exp (a*t) := by
      rw [div_mul_eq_mul_div,← Real.exp_add]
      congr 2
      dsimp [a]; ring
    have hi := (integrableOn_exp_mul_Ioi ha 1).const_mul (Real.exp (q/2)/2)
    simp only [h]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity),
      integral_const_mul,integral_exp_mul_Ioi ha,mul_one,← ENNReal.ofReal_inv_of_pos hp]
    congr 1
    have hcancel : Real.exp (q/2)*Real.exp a=1 := by rw [← Real.exp_add,show q/2+a=0 by dsimp [a]; ring,Real.exp_zero]
    dsimp [a] at *
    simp only [neg_div] at hcancel
    field_simp
    nlinarith

private lemma chi_formula (d : ℕ) :
    (∫⁻ x : Vec d, (ENNReal.ofReal (sumSq x))⁻¹ ∂normalLaw d) =
    ∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (t^(-(d:ℝ)/2)/2) := by
  have : IsProbabilityMeasure (normalLaw d) := by unfold normalLaw; infer_instance
  have hq (x : Vec d) : 0 ≤ sumSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [← kernel_lintegral _ (hq _)]
  rw [lintegral_lintegral_swap]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 1<t := ht
    have hi : Integrable (fun x : Vec d => Real.exp ((1-t)*sumSq x/2)/2) (normalLaw d) := by
      apply Integrable.of_bound (C := 1)
      · apply Continuous.aestronglyMeasurable
        unfold sumSq; fun_prop
      · apply ae_of_all
        intro x
        rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        have hn : 0 ≤ sumSq x := Finset.sum_nonneg fun j _ => sq_nonneg _
        have hle : (1-t)*sumSq x/2 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-t≤0) hn]
        linarith [Real.exp_le_one_iff.mpr hle]
    change (∫⁻ x : Vec d, ENNReal.ofReal (Real.exp ((1-t)*sumSq x/2)/2) ∂normalLaw d) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity),
      integral_div,tilt_sum d t ht']
  · unfold sumSq
    fun_prop

private lemma chi_moment (d : ℕ) :
    (∫⁻ x : Vec d, (ENNReal.ofReal (sumSq x))⁻¹ ∂normalLaw d) = ((d-2 : ℕ):ℝ≥0∞)⁻¹ := by
  rw [chi_formula]
  let a : ℝ := -(d:ℝ)/2
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun t : ℝ => t^a/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (Real.rpow_nonneg (by exact le_trans zero_le_one (le_of_lt ht)) _) (by norm_num)
  by_cases hd : 2<d
  · have hdr : (2:ℝ) < d := by exact_mod_cast hd
    have ha : a < -1 := by dsimp [a]; linarith
    have hi := (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).div_const 2
    change (∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (t^a/2)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hi nonneg,integral_div,integral_Ioi_rpow_of_lt ha zero_lt_one,Real.one_rpow]
    have hnil : (0:ℝ) < (d:ℝ)-2 := sub_pos.mpr hdr
    rw [show -1/(a+1)/2=((d:ℝ)-2)⁻¹ by rw [show a+1 = -((d:ℝ)-2)/2 by dsimp [a]; ring]; field_simp [hnil.ne'], ENNReal.ofReal_inv_of_pos hnil]
    congr 1
    have he : (((d-2 : ℕ) : ℝ)) = (d:ℝ)-2 := by exact Nat.cast_sub hd.le
    rw [← he]
    simp
  · have hn : d≤2 := by omega
    simp only [Nat.sub_eq_zero_of_le hn,Nat.cast_zero,ENNReal.inv_zero]
    by_contra h
    have hi := (lintegral_ofReal_ne_top_iff_integrable (f := fun t : ℝ => t^a/2)
      (by apply Measurable.aestronglyMeasurable; fun_prop) nonneg).mp h
    have hi' : IntegrableOn (fun t : ℝ => t^a) (Ioi (1:ℝ)) := by
      change Integrable (fun t : ℝ => t^a) (volume.restrict (Ioi (1:ℝ)))
      convert hi.mul_const 2 using 1
      ext t
      change t^a=t^a/2*2
      ring
    have hh := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hi'
    dsimp [a] at hh
    have hnr : (d:ℝ) ≤ 2 := by exact_mod_cast hn
    linarith

open scoped RealInnerProductSpace
open WithLp MeasureTheory ProbabilityTheory

private lemma projection_law {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (K : Submodule ℝ E) :
    (stdGaussian E).map K.orthogonalProjectionOnto = stdGaussian K := by
  apply Measure.ext_of_charFun
  ext t
  calc
    _ = charFun (stdGaussian E) (t : E) := by
      rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
      simp
    _ = _ := by simp [charFun_stdGaussian]

private lemma norm_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    (∫⁻ x : E, (ENNReal.ofReal (‖x‖^2))⁻¹ ∂stdGaussian E) =
      ((Module.finrank ℝ E-2 : ℕ):ℝ≥0∞)⁻¹ := by
  let d := Module.finrank ℝ E
  let e := (stdOrthonormalBasis ℝ E).repr
  let F (x : EuclideanSpace ℝ (Fin d)) := (ENNReal.ofReal (‖x‖^2))⁻¹
  have hf : Measurable F := by dsimp [F]; fun_prop
  calc
    _ = ∫⁻ x, F x ∂(stdGaussian E).map e := by
      rw [lintegral_map hf (by fun_prop)]
      simp [F,e]
    _ = ∫⁻ x, F x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by rw [stdGaussian_map e]
    _ = ∫⁻ x : Vec d, (ENNReal.ofReal (sumSq x))⁻¹ ∂normalLaw d := by
      rw [← map_pi_eq_stdGaussian,lintegral_map hf (by fun_prop)]
      simp [F,EuclideanSpace.real_norm_sq_eq,sumSq,normalLaw]
    _ = _ := chi_moment d

private lemma projected_moment {N : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    (∫⁻ x : Vec N, (ENNReal.ofReal (‖K.orthogonalProjectionOnto (toLp 2 x)‖^2))⁻¹ ∂normalLaw N)
      = ((Module.finrank ℝ K-2 : ℕ):ℝ≥0∞)⁻¹ := by
  rw [← norm_moment (E := K), ← projection_law K,lintegral_map (by fun_prop) (by fun_prop),
    ← map_pi_eq_stdGaussian,lintegral_map (by fun_prop) (by fun_prop)]
  rfl

private lemma gaussian_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E) :
    stdGaussian E {0} = 0 := by
  let d := Module.finrank ℝ E
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let e := (stdOrthonormalBasis ℝ E).repr
  have h : stdGaussian (EuclideanSpace ℝ (Fin d)) {0} = 0 := by
    rw [← map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    change (normalLaw d) ((toLp 2) ⁻¹' {0})=0
    rw [show (toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) ⁻¹' {0} = {0} by ext x; simp]
    change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) {0}=0
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    simp
  rw [← stdGaussian_map e,Measure.map_apply e.continuous.measurable (measurableSet_singleton _)] at h
  rw [show e ⁻¹' {0} = {0} by ext x; simp] at h
  exact h

private lemma projected_ne {N : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hK : 0 < Module.finrank ℝ K) :
    ∀ᵐ x : Vec N ∂normalLaw N, K.orthogonalProjectionOnto (toLp 2 x) ≠ 0 := by
  have hz := gaussian_zero (E := K) hK
  rw [← projection_law K,Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    ← map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop) (K.orthogonalProjectionOnto.continuous.measurable (measurableSet_singleton _))] at hz
  apply ae_iff.mpr
  simpa only [Set.preimage,Set.mem_singleton_iff,Set.mem_ofPred_eq,not_not,normalLaw] using hz

private lemma projected_ne_std {N : ℕ} (K : Submodule ℝ (E N)) (hK : 0 < Module.finrank ℝ K) :
    ∀ᵐ x : E N ∂stdGaussian (E N), K.orthogonalProjectionOnto x ≠ 0 := by
  have hz := gaussian_zero (E := K) hK
  rw [← projection_law K,Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hz
  apply ae_iff.mpr
  simpa only [Set.preimage,Set.mem_singleton_iff,not_not] using hz

private def rowSpan {n N : ℕ} (Y : Fin n → E N) := Submodule.span ℝ (Set.range Y)

private lemma codim {n N : ℕ} {Y : Fin n → E N} (hY : LinearIndependent ℝ Y) :
    Module.finrank ℝ (rowSpan Y)ᗮ = N-n := by
  have ha := (rowSpan Y).finrank_add_finrank_orthogonal
  have hb : Module.finrank ℝ (rowSpan Y) = n := by
    unfold rowSpan
    rw [finrank_span_eq_card hY,Fintype.card_fin]
  simp only [finrank_euclideanSpace_fin] at ha
  omega

private lemma row_full {n N : ℕ} (Y : Fin n → E N) (hY : LinearIndependent ℝ Y) :
    0 < (gram (raw Y) univ).det := by
  have hi : LinearIndependent ℝ (raw Y).row := by
    let L := WithLp.linearEquiv 2 ℝ (Vec N)
    exact hY.map_injOn L.toLinearMap L.injective.injOn
  rw [show gram (raw Y) univ = raw Y * (raw Y)ᵀ by simp [gram,Matrix.diagonal_one]]
  simpa using (Matrix.PosDef.mul_conjTranspose_self (raw Y) (Matrix.vecMul_injective_iff.mpr hi)).det_pos

private lemma cons_integral {n N : ℕ} (f : (Fin (n+1) → E N) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, f X ∂rowLaw (n+1) N) =
      ∫⁻ Y, ∫⁻ g, f (Fin.cons g Y) ∂stdGaussian (E N) ∂rowLaw n N := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E N) 0
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => stdGaussian (E N)) 0
  change (∫⁻ X, f X ∂_) = _
  calc
    _ = ∫⁻ z, f (e.symm z) ∂(stdGaussian (E N)).prod (rowLaw n N) := by
      exact (mp.symm e |>.lintegral_comp_emb e.symm.measurableEmbedding f).symm
    _ = _ := by
      rw [lintegral_prod_symm' (fun z => f (e.symm z)) (hf.comp e.symm.measurable)]
      congr 1
      ext Y
      apply lintegral_congr
      intro g
      exact congrArg f (Fin.insertNth_zero' g Y)

private lemma rows_independent (n N : ℕ) (hn : n≤N) :
    ∀ᵐ X : Fin n → E N ∂rowLaw n N, LinearIndependent ℝ X := by
  induction n with
  | zero => exact ae_of_all _ (fun _ => linearIndependent_empty_type)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E N) 0
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => stdGaussian (E N)) 0
    have hs : MeasurableSet {z : E N × (Fin n → E N) | LinearIndependent ℝ (e.symm z)} :=
      isOpen_setOfPred_linearIndependent.measurableSet.preimage e.symm.measurable
    have hh : ∀ᵐ Y : Fin n → E N ∂rowLaw n N, ∀ᵐ g : E N ∂stdGaussian (E N), LinearIndependent ℝ (Fin.cons g Y) := by
      filter_upwards [ih (by omega)] with Y hY
      have hc := codim hY
      filter_upwards [projected_ne_std (rowSpan Y)ᗮ (by omega)] with g hg
      apply hY.finCons
      intro hgY
      apply hg
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by simpa [rowSpan] using hgY)
    have hr : ∀ᵐ z ∂(stdGaussian (E N)).prod (rowLaw n N), LinearIndependent ℝ (e.symm z) :=
      (Measure.ae_prod_iff_ae_ae hs).mpr ((Measure.ae_ae_comm (p := fun g Y => LinearIndependent ℝ (e.symm (g,Y))) hs).mpr (by
        simpa only [show ∀ g Y, e.symm (g,Y) = Fin.cons g Y from fun g Y => Fin.insertNth_zero' g Y] using hh))
    have hmap : (rowLaw (n+1) N).map e = (stdGaussian (E N)).prod (rowLaw n N) := mp.map_eq
    rw [← hmap,ae_map_iff e.measurable.aemeasurable hs] at hr
    simpa using hr

open scoped RealInnerProductSpace
open WithLp

private lemma inner_dot {N : ℕ} (v w : E N) : ofLp v ⬝ᵥ ofLp w = ⟪v,w⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]

private lemma inverse_residual {n N : ℕ} (g : E N) (Y : Fin n → E N)
    (hg : ((rowSpan Y)ᗮ).orthogonalProjectionOnto g ≠ 0) (hY : LinearIndependent ℝ Y) :
    (gram (raw (Fin.cons g Y)) univ)⁻¹ 0 0 =
      (‖((rowSpan Y)ᗮ).orthogonalProjectionOnto g‖^2)⁻¹ := by
  let V := rowSpan Y
  let K := Vᗮ
  let r := K.starProjection g
  let A := raw (Fin.cons g Y)
  let B := gram A univ
  have hr : r ∈ K := (K.orthogonalProjectionOnto g).property
  have hgr : g-r ∈ V := by
    have h := K.sub_starProjection_mem_orthogonal g
    simpa only [K,Submodule.orthogonal_orthogonal] using h
  have horth : ⟪g-r,r⟫ = 0 := V.inner_right_of_mem_orthogonal hgr hr
  have hval : ⟪g,r⟫ = ‖r‖^2 := by simpa [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] using horth
  have hrow (j : Fin n) : ⟪Y j,r⟫ = 0 :=
    V.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨j,rfl⟩) hr
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hgr
  let z : Vec (n+1) := Fin.cons 1 (-c)
  have hz : Aᵀ *ᵥ z = ofLp r := by
    ext k
    have h := congrArg (fun v : E N => v k) hc
    change (ofLp (∑ i, c i • Y i)) k = (g-r) k at h
    simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,PiLp.sub_apply] at h
    change (∑ j : Fin (n+1), ((Fin.cons g Y : Fin (n+1) → E N) j) k * z j) = r k
    simp only [Fin.sum_univ_succ,z,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,mul_one,mul_neg,
      Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl fun j _ => mul_comm ((Y j) k) (c j)]
    linarith
  have hB : B *ᵥ z = (‖r‖^2) • Pi.single 0 1 := by
    rw [show B=A*Aᵀ from full_gram A,← mulVec_mulVec,hz]
    ext j
    cases j using Fin.cases with
    | zero =>
      change (ofLp g ⬝ᵥ ofLp r) = ‖r‖^2 * (Pi.single (0 : Fin (n+1)) 1 : Vec (n+1)) 0
      rw [inner_dot,Pi.single_eq_same,mul_one,hval]
    | succ j =>
      change (ofLp (Y j) ⬝ᵥ ofLp r) = ‖r‖^2 * (Pi.single (0 : Fin (n+1)) 1 : Vec (n+1)) j.succ
      rw [inner_dot,hrow,Pi.single_eq_of_ne j.succ_ne_zero,mul_zero]
  have hlin : LinearIndependent ℝ (Fin.cons g Y : Fin (n+1) → E N) := by
    apply hY.finCons
    intro h
    exact hg <| Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by simpa [rowSpan] using h)
  have hdet : IsUnit B.det := (isUnit_iff_ne_zero).2 (row_full _ hlin).ne'
  have hvec := congrArg (fun w : Vec (n+1) => B⁻¹ *ᵥ w) hB
  change B⁻¹ *ᵥ (B *ᵥ z) = B⁻¹ *ᵥ ((‖r‖^2) • Pi.single 0 1) at hvec
  rw [mulVec_mulVec,B.nonsing_inv_mul hdet,one_mulVec,Matrix.mulVec_smul,Matrix.mulVec_single_one] at hvec
  have hz0 := congrFun hvec 0
  change 1 = ‖r‖^2 * B⁻¹ 0 0 at hz0
  change B⁻¹ 0 0 = (‖r‖^2)⁻¹
  exact eq_inv_of_mul_eq_one_right hz0.symm

private lemma gram_cont {n N : ℕ} (S : Finset (Fin N)) :
    Continuous (fun X : Fin n → E N => gram (raw X) S) := by
  have hc : Continuous (fun X : Fin n → E N => raw X) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun X : Fin n → E N => X i j)
    fun_prop
  exact hc.matrix_mul (continuous_const.matrix_mul hc.matrix_transpose)

set_option maxHeartbeats 800000 in
private lemma cost_meas {n N : ℕ} (u : Vec n) (S : Finset (Fin N)) :
    Measurable (fun X : Fin n → E N => subsetCost (raw X) u S) := by
  let M (X : Fin n → E N) := gram (raw X) S
  have hC : Continuous M := gram_cont S
  have hi (i j : Fin n) : Measurable (fun X => (M X)⁻¹ i j) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact hC.matrix_det.measurable.inv.mul (hC.matrix_adjugate.matrix_elem i j).measurable
  unfold subsetCost
  apply Measurable.ite (measurableSet_eq_fun hC.matrix_det.measurable measurable_const) measurable_const
  change Measurable (fun X => ENNReal.ofReal ((n:ℝ)*(u ⬝ᵥ ((M X)⁻¹ *ᵥ u))))
  change Measurable (fun X => ENNReal.ofReal ((n:ℝ) * ∑ i, u i * (∑ j, (M X)⁻¹ i j * u j)))
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul <| Finset.measurable_sum univ fun i _ =>
    measurable_const.mul <| Finset.measurable_sum univ fun j _ => (hi i j).mul measurable_const)

private lemma best_meas {n N : ℕ} (u : Vec n) :
    Measurable (fun X : Fin n → E N => bestCost (raw X) u) :=
  Measurable.iInf (fun S => cost_meas u S.val)

private lemma projected_moment_std {N : ℕ} (K : Submodule ℝ (E N)) :
    (∫⁻ g : E N, (ENNReal.ofReal (‖K.orthogonalProjectionOnto g‖^2))⁻¹ ∂stdGaussian (E N))
      = ((Module.finrank ℝ K-2 : ℕ):ℝ≥0∞)⁻¹ := by
  rw [← norm_moment (E := K),← projection_law K,lintegral_map (by fun_prop) (by fun_prop)]

private lemma conditional {n N : ℕ} (hN : n < N) (Y : Fin n → E N) (hY : LinearIndependent ℝ Y) :
    let I := ∫⁻ g : E N, bestCost (raw (Fin.cons g Y)) (Pi.single 0 1) ∂stdGaussian (E N)
    let c : ℝ≥0∞ := ((N-n-2 : ℕ):ℝ≥0∞)⁻¹
    ((n+1:ℕ):ℝ≥0∞)*c ≤ I ∧ I ≤ ((n+1:ℕ):ℝ≥0∞)*(N-n:ℕ)*c := by
  dsimp only
  let K := (rowSpan Y)ᗮ
  have hd : Module.finrank ℝ K = N-n := codim hY
  let f (g : E N) := (ENNReal.ofReal (‖K.orthogonalProjectionOnto g‖^2))⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hm : (∫⁻ g, f g ∂stdGaussian (E N)) = ((N-n-2:ℕ):ℝ≥0∞)⁻¹ := by rw [show _ = _ from projected_moment_std K,hd]
  have hp : ∀ᵐ g ∂stdGaussian (E N), ((n+1:ℕ):ℝ≥0∞)*f g ≤ bestCost (raw (Fin.cons g Y)) (Pi.single 0 1) ∧
      bestCost (raw (Fin.cons g Y)) (Pi.single 0 1) ≤ ((n+1:ℕ):ℝ≥0∞)*(N-n:ℕ)*f g := by
    filter_upwards [projected_ne_std K (by omega)] with g hg
    have hind : LinearIndependent ℝ (Fin.cons g Y : Fin (n+1) → E N) := hY.finCons (by
      intro h; exact hg (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by simpa [K,rowSpan] using h)))
    have hdet := row_full _ hind
    have he := inverse_residual g Y hg hY
    have hq : 0 < ‖K.orthogonalProjectionOnto g‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    dsimp only [K] at hq
    have hlow := sampling_lower _ (Pi.single 0 1) hdet
    have hhigh := sampling_upper _ hdet
    simp only [quad,Matrix.mulVec_single_one,single_one_dotProduct,Matrix.col_apply,he] at hlow hhigh
    change _ ≤ _ ∧ _ ≤ _
    constructor
    · simpa only [f,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos hq] using hlow
    · simpa only [f,ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_inv_of_pos hq] using hhigh
  rw [← hm,← lintegral_const_mul _ hf,← lintegral_const_mul _ hf]
  exact ⟨lintegral_mono_ae (hp.mono fun _ h => h.1),lintegral_mono_ae (hp.mono fun _ h => h.2)⟩

private lemma bounds_e0 (n N : ℕ) (hN : n < N) :
    let c : ℝ≥0∞ := ((N-n-2 : ℕ):ℝ≥0∞)⁻¹
    ((n+1:ℕ):ℝ≥0∞)*c ≤ expected N (Pi.single (0 : Fin (n+1)) 1) ∧
      expected N (Pi.single (0 : Fin (n+1)) 1) ≤ ((n+1:ℕ):ℝ≥0∞)*(N-n:ℕ)*c := by
  dsimp only
  rw [expected,cons_integral _ (best_meas _)]
  have h := (rows_independent n N hN.le).mono (fun Y hY => conditional hN Y hY)
  constructor
  · simpa using lintegral_mono_ae (h.mono (fun _ p => p.1))
  · simpa using lintegral_mono_ae (h.mono (fun _ p => p.2))

private def flat {n N : ℕ} (X : Fin n → E N) (p : Fin n × Fin N) := X p.1 p.2

private lemma gaussian_rectangle {N : ℕ} (s : Fin N → Set ℝ) (hs : ∀ j, MeasurableSet (s j)) :
    stdGaussian (E N) {v | ∀ j, v j ∈ s j} = ∏ j, gaussianReal 0 1 (s j) := by
  rw [← map_pi_eq_stdGaussian]
  have h : MeasurableSet {v : E N | ∀ j, v j ∈ s j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (hs j).preimage (show Measurable (fun v : E N => v j) by fun_prop)
  rw [Measure.map_apply (by fun_prop) h]
  convert Measure.pi_pi (fun _ : Fin N => gaussianReal 0 1) s using 2
  ext x
  simp [Set.mem_pi]

private lemma flat_law (n N : ℕ) : (rowLaw n N).map flat =
    Measure.pi (fun _ : Fin n × Fin N => gaussianReal 0 1) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hflat : Measurable (@flat n N) := by unfold flat; fun_prop
  rw [Measure.map_apply hflat (.univ_pi hs)]
  have h : flat ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i : Fin n => {v : E N | ∀ j, v j ∈ s (i,j)}) := by
    ext x
    simp [flat,Set.mem_pi,Prod.forall]
  rw [h,rowLaw,Measure.pi_pi,Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => gaussian_rectangle _ (fun j => hs (i,j))

set_option maxHeartbeats 800000 in
private lemma best_flat_meas {n N : ℕ} (u : Vec n) :
    Measurable (fun f : Fin n × Fin N → ℝ => bestCost (Matrix.of (fun i j => f (i,j))) u) := by
  let R (f : Fin n × Fin N → ℝ) : Fin n → E N := fun i => toLp 2 (fun j => f (i,j))
  have h : Measurable R := by unfold R; fun_prop
  have heq : (fun f : Fin n × Fin N → ℝ => bestCost (Matrix.of (fun i j => f (i,j))) u) =
      (fun X : Fin n → E N => bestCost (raw X) u) ∘ R := rfl
  rw [heq]
  exact (best_meas (N := N) u).comp h

private lemma expected_columns {n N : ℕ} (u : Vec n) :
    expected N u = ∫⁻ X : Fin N → E n, bestCost (raw X)ᵀ u ∂rowLaw N n := by
  let F (f : Fin n × Fin N → ℝ) := bestCost (Matrix.of (fun i j => f (i,j))) u
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin N => ℝ) (Equiv.prodComm (Fin N) (Fin n))
  have hF : Measurable F := best_flat_meas u
  have hflat (a b : ℕ) : Measurable (@flat a b) := by unfold flat; fun_prop
  have hT := measurePreserving_piCongrLeft (α := fun _ : Fin n × Fin N => ℝ)
    (fun _ => gaussianReal 0 1) (Equiv.prodComm (Fin N) (Fin n))
  calc
    _ = ∫⁻ x, F x ∂(rowLaw n N).map flat := (lintegral_map hF (hflat n N)).symm
    _ = ∫⁻ x, F (T x) ∂(Measure.pi (fun _ : Fin N × Fin n => gaussianReal 0 1)) := by
      rw [flat_law, ← hT.map_eq,lintegral_map hF hT.measurable]
    _ = _ := by
      rw [← flat_law N n,lintegral_map (show Measurable (fun x => F (T x)) from hF.comp T.measurable) (hflat N n)]
      rfl

private lemma rotated_cost {n N : ℕ} (A : Mat n N) (u : Vec n) (Q : Mat n n)
    (hQ : Qᵀ*Q=1) (hQ' : Q*Qᵀ=1) : bestCost (Q*A) (Q*ᵥu) = bestCost A u := by
  unfold bestCost
  congr 1
  funext S
  have hg : gram (Q*A) S.val = Q*gram A S.val*Qᵀ := by simp only [gram,transpose_mul,Matrix.mul_assoc]
  have hd : (gram (Q*A) S.val).det = (gram A S.val).det := by
    have h := congrArg Matrix.det hQ'
    rw [Matrix.det_mul,Matrix.det_one] at h
    rw [hg,Matrix.det_mul,Matrix.det_mul,mul_right_comm,h,one_mul]
  have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQ'
  have hinv' : Qᵀ⁻¹ = Q := Matrix.inv_eq_right_inv hQ
  have hu : Qᵀ *ᵥ (Q *ᵥ u) = u := by rw [mulVec_mulVec,hQ,one_mulVec]
  unfold subsetCost
  rw [hd]
  simp only [hg,Matrix.mul_inv_rev,hinv,hinv',← mulVec_mulVec,hu]
  rw [dotProduct_mulVec,← mulVec_transpose,hu]

private lemma rotate_expected (n N : ℕ) (u : Vec (n+1)) (hu : ∑ i, (u i)^2 = 1) :
    expected N u = expected N (Pi.single (0 : Fin (n+1)) 1) := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let v : E (n+1) := toLp 2 u
  have hv : ‖v‖=1 := by
    have h : ‖v‖^2=1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact hu
    nlinarith [norm_nonneg v]
  let T := Submodule.reflection (ℝ ∙ (b 0-v))ᗮ
  have hTv : T (b 0) = v := Submodule.reflection_sub (by rw [hv,b.orthonormal.norm_eq_one])
  let Q := T.toMatrix b.toBasis b.toBasis
  have hQ := T.toMatrix_mem_unitaryGroup b b
  have h1 : Qᵀ*Q=1 := by simpa [Q, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hQ
  have h2 : Q*Qᵀ=1 := by simpa [Q, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hQ
  have he (w : E (n+1)) : Q*ᵥ ofLp w = ofLp (T w) :=
    LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearEquiv.toLinearMap w
  have heu : Q*ᵥ (Pi.single 0 1 : Vec (n+1)) = u := by
    convert he (b 0) using 1
    · simp [b,EuclideanSpace.basisFun_apply,PiLp.ofLp_single]
    · rw [hTv]
  let D (X : Fin N → E (n+1)) := fun j => T (X j)
  have hD : Measurable D := by unfold D; fun_prop
  have hmap : (rowLaw N (n+1)).map D = rowLaw N (n+1) := by
    unfold rowLaw D
    rw [Measure.pi_map_pi (f := fun _ => T) (fun _ => T.continuous.measurable.aemeasurable),stdGaussian_map]
  have hmat (X : Fin N → E (n+1)) : (raw (D X))ᵀ = Q*(raw X)ᵀ := by
    ext i j
    exact (congrFun (he (X j)) i).symm
  have hf : Measurable (fun X : Fin N → E (n+1) => bestCost (raw X)ᵀ u) := by
    let L (X : Fin N → E (n+1)) (ij : Fin (n+1) × Fin N) := X ij.2 ij.1
    have hL : Measurable L := by unfold L; fun_prop
    let F (f : Fin (n+1) × Fin N → ℝ) := bestCost (Matrix.of (fun i j => f (i,j))) u
    have heq : (fun X : Fin N → E (n+1) => bestCost (raw X)ᵀ u) = F ∘ L := rfl
    rw [heq]
    exact (best_flat_meas (N:=N) u).comp hL
  rw [expected_columns,expected_columns]
  calc
    _ = ∫⁻ X, bestCost (raw (D X))ᵀ u ∂rowLaw N (n+1) := by
      nth_rw 1 [← hmap]
      exact lintegral_map hf hD
    _ = _ := by
      apply lintegral_congr
      intro X
      rw [hmat,← heu,rotated_cost _ _ _ h1 h2]

end OMA.S_mo_492751
open OMA.S_mo_492751 in
theorem OMA.solution : type_of% @OMA.S_mo_492751.main := by
  rintro (_ | n) N hn hN u hu
  · omega
  have hE := rotate_expected n N u hu
  have hh := bounds_e0 n N (by omega)
  dsimp only at hh
  rw [← hE] at hh
  have hd : N-(n+1)-1 = N-n-2 := by omega
  have hd' : N-(n+1)+1 = N-n := by omega
  rw [hd,hd']
  refine ⟨hh.1,hh.2,⟨?_,?_⟩,fun v hv => hE.trans (rotate_expected n N v hv).symm⟩
  · intro h
    by_contra! h'
    have hz : N-n-2=0 := by omega
    simpa [hz] using hh.1.trans_lt h
  · intro h
    have hz : N-n-2 ≠ 0 := by omega
    apply hh.2.trans_lt
    exact ENNReal.mul_lt_top (by finiteness) (ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.pos_of_ne_zero hz))
