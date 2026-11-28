import OMAStatements.S_mo_316890

namespace OMA.S_mo_316890
open Matrix Finset
open scoped Matrix.Norms.L2Operator

private lemma sum_sq_sv {n : ℕ} (A : Mat n) (h : binary A) : ∑ i : Fin n, (sv A i.val)^2 = mass A := by
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have ht := A.toEuclideanLin.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues hf
  simp_rw [← A.toEuclideanLin.sq_singularValues_fin hf] at ht
  simp only [sv]
  rw [← ht, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
  change ∑ i, (∑ j, A j i * A j i) = ∑ i, ∑ j, A i j
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rcases h i j with h'|h' <;> simp [h']

private lemma det_prod_sv {n : ℕ} (A : Mat n) : ∏ i : Fin n, sv A i.val = |A.det| := by
  simpa [sv, Fin.prod_univ_eq_prod_range, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin] using (A.toEuclideanLin.normDet_eq_prod_singularValues.symm.trans
      A.toEuclideanLin.normDet_eq_abs_det)

private lemma det_ge_one {n : ℕ} (A : Mat n) (h : binary A) (hd : A.det ≠ 0) : 1 ≤ |A.det| := by
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => if A i j = 0 then 0 else 1
  have hm : (Int.castRingHom ℝ).mapMatrix B = A := by
    ext i j
    change (B i j:ℝ) = A i j
    rcases h i j with hi | hi <;> simp [B,hi]
  have he : (B.det : ℝ) = A.det := by
    rw [← hm, ← RingHom.map_det]
    rfl
  have hn : B.det ≠ 0 := by intro hz; apply hd; rw [← he,hz]; simp
  rw [← he,← Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |B.det| by have hh := abs_pos.mpr hn; omega)

private lemma amgm {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0≤f i) :
    (s.card:ℝ)^s.card * ∏ i ∈ s, f i ≤ (∑ i ∈ s, f i)^s.card := by
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs]
  have hpos : (0:ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hg := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card:ℝ)⁻¹) f
    (by intro _ _; positivity) (by simp [hpos.ne']) (fun i _ => hf i)
  rw [← Finset.mul_sum] at hg
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hf i) _)) hg s.card
  rw [← Finset.prod_pow, mul_pow] at hpow
  have hprod (i : ι) : (f i ^ (s.card:ℝ)⁻¹)^s.card = f i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (hf i), inv_mul_cancel₀ hpos.ne',Real.rpow_one]
  simp only [hprod,inv_pow] at hpow
  calc
    _ ≤ (s.card:ℝ)^s.card * (((s.card:ℝ)^s.card)⁻¹ * (∑ i ∈ s, f i)^s.card) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by field_simp

lemma general_bounds {n : ℕ} (_hn : 1≤n) (A : Mat n) (hb : binary A) (hdet : A.det ≠ 0) (i : Fin n) :
    ((i.val:ℝ)+1)*(sv A i.val)^2 ≤ mass A ∧
      ((n-1:ℕ):ℝ)^(n-1) ≤ (sv A i.val)^2*(mass A)^(n-1) := by
  classical
  let f (j : Fin n) := (sv A j.val)^2
  have hf (j : Fin n) : 0 ≤ f j := sq_nonneg _
  have hsum : ∑ j, f j = mass A := sum_sq_sv A hb
  have hd : 1 ≤ ∏ j, f j := by
    change 1 ≤ ∏ j : Fin n, (sv A j.val)^2
    rw [Finset.prod_pow,det_prod_sv]
    nlinarith [det_ge_one A hb hdet, sq_nonneg (|A.det|-1)]
  constructor
  · have hpart : (∑ j ∈ Finset.Iic i, f i) ≤ ∑ j ∈ Finset.Iic i, f j := by
      refine sum_le_sum fun j hj => ?_
      apply pow_le_pow_left₀ (A.toEuclideanLin.singularValues_nonneg _) 
      have hij : j ≤ i := Finset.mem_Iic.mp hj
      exact A.toEuclideanLin.singularValues_antitone (Fin.le_def.mp hij)
    calc
      _ = ∑ j ∈ Finset.Iic i, f i := by simp [f,Fin.card_Iic]
      _ ≤ _ := hpart.trans ((sum_le_univ_sum_of_nonneg hf).trans_eq hsum)
  · let s := (univ : Finset (Fin n)).erase i
    have hcard : s.card=n-1 := by simp [s]
    have hg := amgm s f hf
    have he : f i * ∏ j ∈ s, f j = ∏ j, f j := mul_prod_erase _ _ (mem_univ _)
    have hs : ∑ j ∈ s, f j ≤ mass A := (sum_le_univ_sum_of_nonneg hf).trans_eq hsum
    rw [← hcard]
    calc
      _ ≤ (s.card:ℝ)^s.card * (∏ j, f j) := le_mul_of_one_le_right (by positivity) hd
      _ = f i * ((s.card:ℝ)^s.card * ∏ j ∈ s, f j) := by rw [← he]; ring
      _ ≤ f i * (∑ j ∈ s, f j)^s.card := mul_le_mul_of_nonneg_left hg (hf i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun j _ => hf j) hs _) (hf i)

end OMA.S_mo_316890

namespace OMA.S_mo_316890
open Matrix Finset
open scoped Matrix.Norms.L2Operator
private lemma op_mono {n : ℕ} {A B : Mat n} (hab : ∀ i j, |A i j| ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  rw [l2_opNorm_def A]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => |x i|
  have hy : ‖y‖=‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq,y,Real.norm_eq_abs]
  have ht (i : Fin n) : |∑ j,A i j*x j| ≤ |∑ j,B i j*y j| := by
    calc
      _ ≤ ∑ j, |A i j*x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j,B i j*y j := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hab i j) (abs_nonneg _)
      _ ≤ _ := le_abs_self _
  have hh : ‖A.toEuclideanLin x‖ ≤ ‖B.toEuclideanLin y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
  exact hh.trans (hy ▸ B.l2_opNorm_mulVec y)

private lemma sign_norm_le (n : ℕ) : ‖signs n‖ ≤ 1 := by
  rw [signs,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  simp
private lemma sandwich_le {n : ℕ} (A : Mat n) : ‖signs n * A * signs n‖ ≤ ‖A‖ := by
  have h := sign_norm_le n
  have h1 := (norm_mul_le (signs n) A).trans (mul_le_of_le_one_left (norm_nonneg A) h)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans h1)

private lemma det_upper {n : ℕ} {A : Mat n} (ha : unitUpper A) : A.det=1 := by
  rw [Matrix.det_of_isUpperTriangular (M:=A) (fun _ _ hij => ha.2.2 _ _ hij)]
  simp [ha.2.1]
end OMA.S_mo_316890

namespace OMA.S_mo_316890
open Matrix Finset Module
open scoped Matrix.Norms.L2Operator InnerProductSpace
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma min_direction (n : ℕ) (hn : 0<n) (A : Mat n) :
    (∀ x : E n, sv A (n-1)*‖x‖ ≤ ‖A.toEuclideanLin x‖) ∧
    (∃ x : E n, ‖x‖=1 ∧ ‖A.toEuclideanLin x‖=sv A (n-1)) := by
  let T := A.toEuclideanLin
  let S := T.adjoint.comp T
  have hS : S.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hd : finrank ℝ (E n) = n := by simp [E]
  let b := hS.eigenvectorBasis hd
  let j : Fin n := ⟨n-1,by omega⟩
  have hj : (sv A (n-1))^2=hS.eigenvalues hd j := T.sq_singularValues_fin hd j
  have hnorm (x : E n) : ‖T x‖^2=⟪S x,x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (LinearMap.adjoint_inner_left T x (T x)).symm
  have heav (x : E n) : ‖T x‖^2 = ∑ i,hS.eigenvalues hd i*(b.repr x i)^2 := by
    rw [hnorm,← b.repr.inner_map_map (S x) x,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply,hS.eigenvectorBasis_apply_self_apply]
    change hS.eigenvalues hd i * (b.repr x i) * (b.repr x i) = hS.eigenvalues hd i * (b.repr x i)^2
    ring
  constructor
  · intro x
    apply (sq_le_sq₀ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    change (sv A (n-1) * ‖x‖)^2 ≤ ‖T x‖^2
    have hsum : ‖x‖^2 = ∑ i, (b.repr x i)^2 := by
      rw [← b.repr.norm_map x,EuclideanSpace.real_norm_sq_eq]
    rw [mul_pow,hj,hsum,Finset.mul_sum,heav]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hd (by
      change i.val ≤ n-1
      omega)) (sq_nonneg _)
  · refine ⟨b j,b.orthonormal.norm_eq_one j,?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp
    change ‖T (b j)‖^2 = (sv A (n-1))^2
    rw [hnorm,hj,hS.apply_eigenvectorBasis hd j,real_inner_smul_left,
      real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
    simp

private lemma end_action {n : ℕ} (A B : Mat n) (h : A*B=1) (x : E n) :
    A.toEuclideanLin (B.toEuclideanLin x)=x := by
  change WithLp.toLp 2 (A *ᵥ (B *ᵥ WithLp.ofLp x)) = x
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

private lemma inverse_singular {n : ℕ} (hn : 0<n) (A B : Mat n) (hab : A*B=1) (hba : B*A=1) :
    sv A (n-1) * ‖B‖=1 := by
  obtain ⟨hlo,x,hx,hval⟩ := min_direction n hn A
  have hupper := B.l2_opNorm_mulVec (A.toEuclideanLin x)
  change ‖B.toEuclideanLin (A.toEuclideanLin x)‖ ≤ _ at hupper
  rw [end_action B A hba,hx,hval] at hupper
  have hs : 0 < sv A (n-1) := by
    by_contra! h
    have hz := le_antisymm h (A.toEuclideanLin.singularValues_nonneg (n-1))
    rw [hz,mul_zero] at hupper
    linarith
  have hnorm : ‖B‖ ≤ 1 / sv A (n-1) := by
    rw [Matrix.l2_opNorm_def B]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    have hh := hlo (B.toEuclideanLin y)
    rw [end_action A B hab] at hh
    change ‖B.toEuclideanLin y‖ ≤ _
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hs]
    simpa [mul_comm] using hh
  exact le_antisymm (by nlinarith [(le_div_iff₀ hs).mp hnorm]) (by simpa [mul_comm] using hupper)
end OMA.S_mo_316890

namespace OMA.S_mo_316890
open Finset Matrix

lemma extreme_upper (n : ℕ) : unitUpper (extreme n) := by
  refine ⟨fun i j => ?_,fun i => by simp [extreme],fun i j h => ?_⟩
  · unfold extreme
    split <;> simp
  · simp [extreme,ne_of_gt h,not_lt_of_gt h]

lemma signs_sq (n : ℕ) : signs n * signs n = 1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [signs, ← pow_add,← two_mul,pow_mul]
  · simp [signs,h]

private def fibTerm (g : ℕ) : ℝ := if g=0 then 1 else (Nat.fib g : ℝ)
private def oddBand (n : ℕ) : Mat n := fun i j =>
  if i < j ∧ (j.val-i.val)%2=1 then 1 else 0

private lemma odd_fib_sum (g : ℕ) :
    (∑ d ∈ range g, if (g-d)%2=1 then fibTerm d else 0) = Nat.fib g := by
  induction g using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [fibTerm]
  | more g h _ =>
    rw [sum_range_succ,sum_range_succ,Nat.fib_add_two,Nat.cast_add]
    have he (d : ℕ) (hd : d ∈ range g) : (g+2-d)%2 = (g-d)%2 := by
      have := mem_range.mp hd
      omega
    rw [sum_congr rfl (fun d hd => if_congr (by rw [he d hd]) rfl rfl),h]
    have h1 : g+2-g=2 := by omega
    have h2 : g+2-(g+1)=1 := by omega
    simp [h1,h2,fibTerm]

private lemma sign_conjugate (n : ℕ) :
    signs n * extreme n * signs n = 1-oddBand n := by
  ext i j
  simp only [signs,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply]
  by_cases h : i=j
  · subst j
    simp [extreme,oddBand,← pow_add,← two_mul,pow_mul]
  · by_cases hb : i<j ∧ (j.val-i.val)%2=1
    · have hsum : j.val=i.val+(j.val-i.val) := by have := hb.1; omega
      have hneg : (-1:ℝ)^(j.val-i.val) = -1 := by
        rw [neg_one_pow_eq_pow_mod_two, hb.2]; norm_num
      simp only [extreme,hb,oddBand,Matrix.one_apply,h,if_false,zero_sub]
      rw [hsum,pow_add]
      rcases neg_one_pow_eq_or ℝ i.val with hp|hp <;> rw [hp,hneg] <;> norm_num
    · simp [extreme,oddBand,h,hb]

private lemma above_sum (n : ℕ) (i j : Fin n) :
    (oddBand n * fibEnvelope n) i j = (Nat.fib (j.val-i.val) : ℝ) := by
  classical
  rw [Matrix.mul_apply]
  have zero_out (k : Fin n) (hk : k ∉ Ioc i j) :
      oddBand n i k * fibEnvelope n k j = 0 := by
    by_cases hik : i < k
    · have hkj : j < k := by simpa [hik,not_le] using hk
      simp [fibEnvelope,hkj.ne',not_lt_of_gt hkj]
    · simp [oddBand,hik]
  rw [← sum_subset (subset_univ (Ioc i j)) (fun k _ hk => zero_out k hk)]
  rw [← odd_fib_sum]
  refine sum_bij (fun k _ => j.val-k.val) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hk
    apply mem_range.mpr
    omega
  · intro k hk l hl he
    obtain ⟨_,hkj⟩ := mem_Ioc.mp hk
    obtain ⟨_,hlj⟩ := mem_Ioc.mp hl
    exact Fin.ext (by omega)
  · intro d hd
    have hd' := mem_range.mp hd
    refine ⟨⟨j.val-d,by omega⟩,mem_Ioc.mpr ⟨?_,?_⟩,?_⟩
    · change i.val < j.val-d
      omega
    · change j.val-d ≤ j.val
      omega
    · change j.val-(j.val-d)=d
      omega
  · intro k hk
    obtain ⟨hi,hj⟩ := mem_Ioc.mp hk
    have he : j.val-i.val-(j.val-k.val) = k.val-i.val := by omega
    rw [he]
    by_cases hkj : k=j
    · subst j
      by_cases ho : (k.val-i.val)%2 = 1 <;> simp [oddBand,hi,ho,fibEnvelope,fibTerm]
    · have hlt := lt_of_le_of_ne hj hkj
      have hne : j.val-k.val ≠ 0 := by omega
      by_cases ho : (k.val-i.val)%2 = 1 <;> simp [oddBand,hi,ho,fibEnvelope,hkj,hlt,fibTerm,hne]

lemma extreme_inverse (n : ℕ) :
    extreme n * (signs n * fibEnvelope n * signs n) = 1 := by
  have h : (1-oddBand n)*fibEnvelope n = 1 := by
    rw [sub_mul,one_mul]
    ext i j
    rw [Matrix.sub_apply,above_sum]
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [fibEnvelope,hij.ne,hij]
    · simp [fibEnvelope]
    · have he : j.val-i.val=0 := by omega
      simp [fibEnvelope,hji.ne',not_lt_of_gt hji,he]
  have hh := congrArg (fun M : Mat n => signs n*M*signs n) h
  rw [← sign_conjugate] at hh
  simpa only [← Matrix.mul_assoc,signs_sq,Matrix.one_mul,Matrix.mul_one] using hh

end OMA.S_mo_316890

namespace OMA.S_mo_316890
open Matrix Finset
lemma entry_bound {n : ℕ} (A B : Mat n) (ha : unitUpper A) (hab : A*B=1) (i j : Fin n) :
    |B i j| ≤ fibEnvelope n i j := by
  have row (u : Fin n) : B u j + ∑ v ∈ Ioi u,A u v*B v j = if u=j then 1 else 0 := by
    have hh := congrArg (fun M : Mat n => M u j) hab
    change (∑ v,A u v*B v j) = _ at hh
    rw [←Finset.sum_subset (s₁:=Ici u) (subset_univ _) (fun v _ h => by
      have hu : v<u := lt_of_not_ge (fun h' => h (mem_Ici.mpr h'))
      rw [ha.2.2 u v hu,zero_mul]),Ici_eq_cons_Ioi,sum_cons,ha.2.1,one_mul] at hh
    simpa [Matrix.one_apply] using hh
  have low (u : Fin n) (hu : j<u) : B u j=0 := by
    induction dh : n-u.val using Nat.strong_induction_on generalizing u with
    | h d ih =>
      have hsum : ∑ v ∈ Ioi u,A u v*B v j=0 := by
        apply sum_eq_zero; intro v hv
        have hlt := mem_Ioi.mp hv
        have hz := ih (n-v.val) (by omega) v (hu.trans hlt) rfl
        simp [hz]
      simpa [hsum,hu.ne'] using row u
  have bj : B j j=1 := by
    have hh : ∑ v ∈ Ioi j,A j v*B v j=0 :=
      sum_eq_zero fun v hv => by rw [low v (mem_Ioi.mp hv),mul_zero]
    simpa [hh] using row j
  let P (u : Fin n) := ∑ v ∈ Ici u,max (B v j) 0
  let N (u : Fin n) := ∑ v ∈ Ici u,max (-B v j) 0
  have hjP : P j=1 := by
    unfold P; rw [Ici_eq_cons_Ioi,sum_cons,bj,show (∑ v ∈ Ioi j,max (B v j) 0)=0 from
      sum_eq_zero fun v hv => by simp [low v (mem_Ioi.mp hv)]]; norm_num
  have hjN : N j=0 := by
    unfold N; rw [Ici_eq_cons_Ioi,sum_cons,bj,show (∑ v ∈ Ioi j,max (-B v j) 0)=0 from
      sum_eq_zero fun v hv => by simp [low v (mem_Ioi.mp hv)]]; norm_num
  have aux (d : ℕ) (u : Fin n) (hd : u.val+d=j.val) :
      P u ≤ Nat.fib (d+1) ∧ N u ≤ Nat.fib (d+1) ∧ P u+N u ≤ Nat.fib (d+2) ∧
      (d=0 ∨ |B u j| ≤ Nat.fib d) := by
    induction d generalizing u with
    | zero =>
      have he : u=j := Fin.ext (by omega)
      simp [he,hjP,hjN]
    | succ d ih =>
      let v : Fin n := ⟨u.val+1,by omega⟩
      have hv : v.val=u.val+1 := rfl
      have huv : u<j := by omega
      obtain ⟨hp,hn,hs,-⟩ := ih v (by omega)
      have he : Ioi u=Ici v := by ext l; simp only [mem_Ioi,mem_Ici]; omega
      have hrow := row u
      rw [if_neg huv.ne,he] at hrow
      have hlo : -(N v) ≤ ∑ l ∈ Ici v,A u l*B l j := by
        dsimp [N]; rw [←Finset.sum_neg_distrib]
        apply sum_le_sum; intro l _
        rcases ha.1 u l with h|h <;> rw [h] <;>
          linarith [le_max_left (-B l j) 0,le_max_right (-B l j) 0]
      have hhi : (∑ l ∈ Ici v,A u l*B l j) ≤ P v := by
        apply sum_le_sum; intro l _
        rcases ha.1 u l with h|h <;> rw [h] <;>
          linarith [le_max_left (B l j) 0,le_max_right (B l j) 0]
      have huP : P u=max (B u j) 0+P v := by simp only [P,Ici_eq_cons_Ioi u,sum_cons,he]
      have huN : N u=max (-B u j) 0+N v := by simp only [N,Ici_eq_cons_Ioi u,sum_cons,he]
      have hf : (Nat.fib (d+1+2):ℝ)=Nat.fib (d+1)+Nat.fib (d+2) := by
        rw [Nat.fib_add_two,Nat.cast_add]
      rw [huP,huN,hf]
      have hnp : 0≤P v := sum_nonneg fun _ _ => le_max_right _ _
      have hnn : 0≤N v := sum_nonneg fun _ _ => le_max_right _ _
      by_cases h : 0≤B u j
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
        refine ⟨by linarith,by linarith,by linarith,Or.inr (by linarith)⟩
      · have hh := le_of_not_ge h
        rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh),abs_of_nonpos hh]
        refine ⟨by linarith,by linarith,by linarith,Or.inr (by linarith)⟩
  rcases lt_trichotomy i j with hij|heq|hji
  · have hh := (aux (j.val-i.val) i (by omega)).2.2.2.resolve_left (by omega)
    simpa [fibEnvelope,hij,hij.ne] using hh
  · subst i; simp [fibEnvelope,bj]
  · simp [fibEnvelope,hji.ne',not_lt_of_gt hji,low i hji]

end OMA.S_mo_316890

namespace OMA.S_mo_316890
open Matrix Finset
open scoped Matrix.Norms.L2Operator

private lemma actual_bound {n : ℕ} (A : Mat n) (ha : unitUpper A) :
    ∀ i j, |A⁻¹ i j| ≤ fibEnvelope n i j := by
  have hu : IsUnit A.det := det_upper ha ▸ isUnit_one
  exact entry_bound A A⁻¹ ha (Matrix.mul_nonsing_inv _ hu)

private lemma norm_worst (n : ℕ) :
    ‖(extreme n)⁻¹‖=‖fibEnvelope n‖ ∧ ∀ A : Mat n, unitUpper A → ‖A⁻¹‖ ≤ ‖(extreme n)⁻¹‖ := by
  let D := signs n
  let B := fibEnvelope n
  have hinv : (extreme n)⁻¹ = D*B*D := Matrix.inv_eq_right_inv (extreme_inverse n)
  have hsq : D*D=1 := signs_sq n
  have he : D*(D*B*D)*D = B := by
    calc
      _ = (D*D)*B*(D*D) := by noncomm_ring
      _ = B := by rw [hsq,one_mul,mul_one]
  have eq : ‖(extreme n)⁻¹‖=‖B‖ := by
    rw [hinv]
    apply le_antisymm (sandwich_le B)
    calc
      ‖B‖ = ‖D*(D*B*D)*D‖ := congrArg norm he.symm
      _ ≤ _ := sandwich_le _
  refine ⟨eq,?_⟩
  intro A ha
  rw [eq]
  exact op_mono (actual_bound A ha)

private lemma worst_min (n : ℕ) (hn : 0<n) (A : Mat n) (ha : unitUpper A) :
    sv (extreme n) (n-1) ≤ sv A (n-1) := by
  have eq (X : Mat n) (hh : unitUpper X) : sv X (n-1)*‖X⁻¹‖=1 := by
    have hu : IsUnit X.det := det_upper hh ▸ isUnit_one
    exact inverse_singular hn X X⁻¹ (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu)
  have hA := eq A ha
  have hE := eq (extreme n) (extreme_upper n)
  have hp : 0<‖A⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (by intro h; rw [← h,mul_zero] at hA; linarith)
  apply (mul_le_mul_iff_of_pos_right hp).mp
  calc
    _ ≤ sv (extreme n) (n-1)*‖(extreme n)⁻¹‖ := mul_le_mul_of_nonneg_left ((norm_worst n).2 A ha)
      ((extreme n).toEuclideanLin.singularValues_nonneg _)
    _ = _ := hE.trans hA.symm
end OMA.S_mo_316890

open OMA.S_mo_316890
theorem OMA.solution : type_of% @OMA.S_mo_316890.main :=
  ⟨fun _ hn => general_bounds hn,fun _ => actual_bound,
    fun n => ⟨extreme_upper n,norm_worst n⟩,worst_min⟩
