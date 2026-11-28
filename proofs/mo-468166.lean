import OMAStatements.S_mo_468166

/-!
# Irreducibility of the higher-power symmetric Heron expression

Source: Michael Hardy, https://mathoverflow.net/questions/468166 (CC BY-SA 4.0).
Dave Benson conjectured irreducibility for every positive exponent and
reported a computation for four variables up to exponent 500.
Credit: @connoranderson.

The substitution (U,1,V,V,0,…) gives (U^n−1)^2−4(U^n+1)V^n.
Reversing in V gives an Eisenstein polynomial at U−ζ with ζ^n=−1.
The substitution preserves total degree 2n, hence it preserves the
positive degrees of both factors in any hypothetical factorization.
-/

namespace OMA.S_mo_468166

open MvPolynomial

/-- Substitution of polynomials of degree at most one cannot increase total degree. -/
theorem totalDegree_aeval_affine {σ τ K : Type*} [CommSemiring K]
    (v : σ → MvPolynomial τ K) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (f : MvPolynomial σ K) : (aeval v f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hd))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

theorem natDegree_aeval_affine {σ K : Type*} [CommSemiring K]
    (v : σ → Polynomial K) (hv : ∀ i, (v i).natDegree ≤ 1)
    (f : MvPolynomial σ K) : (aeval v f).natDegree ≤ f.totalDegree := by
  simpa using MvPolynomial.aeval_natDegree_le f le_rfl v hv

/-- If an affine substitution preserves the degree of a product, it preserves the
degree of each nonzero factor. A factor becoming a unit was therefore a unit. -/
theorem irreducible_of_aeval_affine {σ τ K : Type*} [Field K]
    (f : MvPolynomial σ K) (v : σ → MvPolynomial τ K)
    (hv : ∀ i, (v i).totalDegree ≤ 1)
    (hd : (aeval v f).totalDegree = f.totalDegree)
    (hi : Irreducible (aeval v f)) : Irreducible f := by
  classical
  refine ⟨fun h => hi.not_isUnit (h.map (aeval v)), ?_⟩
  intro a b hab
  have hab' : aeval v f = aeval v a * aeval v b := by rw [hab, map_mul]
  have hf : f ≠ 0 := by rintro rfl; simpa using hi.ne_zero
  have ha : a ≠ 0 := by rintro rfl; simp_all
  have hb : b ≠ 0 := by rintro rfl; simp_all
  have hdeg := totalDegree_mul (aeval v a) (aeval v b)
  rw [←hab', hd, hab, totalDegree_mul_of_isDomain ha hb] at hdeg
  have ha' := totalDegree_aeval_affine v hv a
  have hb' := totalDegree_aeval_affine v hv b
  have hu (g : MvPolynomial σ K) (hg : g ≠ 0) (hgdeg : g.totalDegree = 0) : IsUnit g := by
    have hgc := (totalDegree_eq_zero_iff_eq_C (p := g)).mp hgdeg
    have hcoeff : g.coeff 0 ≠ 0 := fun he => hg (by simpa [he] using hgc)
    exact (isUnit_iff_totalDegree_of_isReduced).mpr ⟨isUnit_iff_ne_zero.mpr hcoeff, hgdeg⟩
  rcases hi.isUnit_or_isUnit hab' with h | h
  · have h0 := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    exact Or.inl (hu a ha (by omega))
  · have h0 := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    exact Or.inr (hu b hb (by omega))

end OMA.S_mo_468166

namespace OMA.S_mo_468166
open Polynomial
open scoped Polynomial

theorem slice_data (n : ℕ) (hn : 0 < n) :
    ∃ p : ℂ[X], Prime p ∧ ¬ p ∣ ((X^n-1)^2) ∧ p ∣ (-4*(X^n+1)) ∧
      ¬ p^2 ∣ (-4*(X^n+1)) ∧ IsRelPrime ((X^n-1)^2 : ℂ[X]) (-4*(X^n+1)) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) hn
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hz
  have hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨X-C z, (irreducible_X_sub_C z).prime, ?_, ?_, ?_, ?_⟩
  · rw [dvd_iff_isRoot,IsRoot.def]
    norm_num [hz]
  · rw [dvd_iff_isRoot,IsRoot.def]
    simp [hz]
  · intro h
    have ht : X-C z ∣ derivative (-4*(X^n+1) : ℂ[X]) := by
      simpa only [show 2-1=1 by decide,pow_one] using pow_sub_one_dvd_derivative_of_pow_dvd h
    have hh := dvd_iff_isRoot.mp ht
    rw [IsRoot.def] at hh
    simp [derivative_mul,derivative_X_pow,hz₀,hn₀] at hh
  · apply IsCoprime.isRelPrime
    let t : ℂ[X] := X^n
    have hid : 4*(t-1)^2+(t-3)*(-4*(t+1))=16 := by ring
    have hc : C ((1:ℂ)/16)*16 = 1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (Polynomial.C (R:=ℂ)) (show (1/16:ℂ)*16=1 by norm_num)
    refine ⟨C ((1:ℂ)/16)*4,C ((1:ℂ)/16)*(t-3),?_⟩
    change _ * (t-1)^2 + _ * (-4*(t+1)) = 1
    calc
      _ = C ((1:ℂ)/16) * (4*(t-1)^2 + (t-3)*(-4*(t+1))) := by ring
      _ = 1 := by rw [hid,hc]

end OMA.S_mo_468166

namespace OMA.S_mo_468166
open Polynomial

private noncomputable def mirrorEquiv (R : Type*) [CommRing R] [IsDomain R] :
    Polynomial R ≃* Polynomial R where
  toFun := Polynomial.mirror
  invFun := Polynomial.mirror
  left_inv := Polynomial.mirror_mirror
  right_inv := Polynomial.mirror_mirror
  map_mul' := fun f g => Polynomial.mirror_mul_of_domain f g

private theorem reversed_eisenstein {R : Type*} [CommRing R] [IsDomain R]
    (a b p : R) (n : ℕ) (hn : 0<n) (hp : Prime p) (ha : ¬ p ∣ a)
    (hb : p ∣ b) (h2 : ¬ p^2 ∣ b) (hab : IsRelPrime a b) :
    Irreducible (Polynomial.C a + Polynomial.C b * Polynomial.X^n) := by
  let f := Polynomial.C a * Polynomial.X^n + Polynomial.C b
  have a0 : a≠0 := fun e => ha (e ▸ dvd_zero p)
  have b0 : b≠0 := fun e => h2 (e ▸ dvd_zero _)
  have deg : f.natDegree=n := by
    rw [show f = _ from rfl,natDegree_add_C,natDegree_C_mul_X_pow _ _ a0]
  have zeroCoeff : f.coeff 0=b := by
    simp only [f,coeff_add,coeff_C_mul_X_pow,if_neg (Nat.ne_of_lt hn),coeff_C_zero,zero_add]
  have highCoeff : f.coeff n=a := by
    simp [f,coeff_C,hn.ne']
  have lowCoeff (k : ℕ) (hk : k<n) : p ∣ f.coeff k := by
    by_cases h : k=0
    · rwa [h,zeroCoeff]
    · simp only [f,coeff_add,coeff_C_mul_X_pow,if_neg (ne_of_lt hk),coeff_C,if_neg h,zero_add,dvd_zero]
  have primitive : f.IsPrimitive := by
    intro c hc
    have h := (C_dvd_iff_dvd_coeff _ _).mp hc
    exact hab (highCoeff ▸ h n) (zeroCoeff ▸ h 0)
  have hf : Irreducible f := by
    apply irreducible_of_eisenstein_criterion (P:=Ideal.span {p})
      ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    · simpa only [leadingCoeff,deg,highCoeff,Ideal.mem_span_singleton] using ha
    · intro k hk
      exact Ideal.mem_span_singleton.mpr (lowCoeff k (deg ▸ coe_lt_degree.mp hk))
    · exact natDegree_pos_iff_degree_pos.mp (deg ▸ hn)
    · simpa only [zeroCoeff,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using h2
    · exact primitive
  have hm : f.mirror = Polynomial.C a + Polynomial.C b * Polynomial.X^n := by
    have ht := natTrailingDegree_eq_zero.mpr (Or.inr (zeroCoeff ▸ b0))
    rw [mirror,ht,pow_zero,mul_one]
    change (Polynomial.C a * Polynomial.X^n + Polynomial.C b).reverse = _
    rw [reverse_add_C,reverse_mul_X_pow,reverse_C,natDegree_C_mul_X_pow _ _ a0]
  rw [← hm]
  exact (MulEquiv.irreducible_iff (mirrorEquiv R)).mpr hf

end OMA.S_mo_468166

namespace OMA.S_mo_468166
open MvPolynomial

theorem plane_slice_irreducible (n : ℕ) (hn : 0<n) :
    Irreducible (((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)^n-1)^2 -
      4*((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)^n+1)*(X (0 : Fin 2))^n) := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let E := (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.trans (Polynomial.mapEquiv e.toRingEquiv)
  have h0 : E (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by
    change Polynomial.map e.toRingEquiv.toRingHom
      (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X 0)) = _
    rw [MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]
  have h1 : E (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (Polynomial.X : Polynomial ℂ) := by
    change Polynomial.map e.toRingEquiv.toRingHom
      (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]
    congr 1
    exact MvPolynomial.eval₂_X _ _ _
  apply (MulEquiv.irreducible_iff E).mp
  simp only [map_sub,map_pow,map_one,map_mul,map_ofNat,map_add,h0,h1]
  obtain ⟨p,hp,ha,hb,h2,hab⟩ := slice_data n hn
  convert reversed_eisenstein _ _ p n hn hp ha hb h2 hab using 1
  simp only [map_pow,map_sub,map_one,map_mul,map_neg,map_ofNat,map_add]
  ring

end OMA.S_mo_468166

namespace OMA.S_mo_468166

open MvPolynomial

private noncomputable def sliceVariables (m : ℕ) (i : Fin (4+m)) : MvPolynomial (Fin 2) ℂ :=
  if i.val = 0 then X 1 else if i.val = 1 then 1 else if i.val < 4 then X 0 else 0

private lemma slice_affine (m : ℕ) (i : Fin (4+m)) : (sliceVariables m i).totalDegree ≤ 1 := by
  unfold sliceVariables
  split_ifs <;> simp

private noncomputable def twoVariableSlice (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (X 1 ^ n - 1)^2 - 4 * (X 1 ^ n + 1) * X 0 ^ n

private lemma sum_slice_powers (m n : ℕ) (hn : 0 < n) :
    (∑ i : Fin (4+m), sliceVariables m i ^ n) =
      (X 1 ^ n + 1 + X 0 ^ n + X 0 ^ n : MvPolynomial (Fin 2) ℂ) := by
  rw [Fin.sum_univ_add]
  have ht (i : Fin m) : sliceVariables m (Fin.natAdd 4 i) = 0 := by
    simp [sliceVariables, Fin.natAdd]
    omega
  simp only [ht, zero_pow hn.ne', Finset.sum_const_zero, add_zero]
  simp [Fin.sum_univ_succ, sliceVariables]
  ring

private lemma aeval_form_slice (m n : ℕ) (hn : 0 < n) :
    aeval (sliceVariables m) (form (4+m) n) = twoVariableSlice n := by
  simp only [form, map_sub, map_mul, map_ofNat, map_sum, map_pow, aeval_X,
    sum_slice_powers m n hn, sum_slice_powers m (2*n) (by omega : 0 < 2*n), twoVariableSlice]
  rw [show 2*n = n*2 by omega]
  simp only [pow_mul]
  ring

private lemma form_degree_le (d n : ℕ) : (form d n).totalDegree ≤ 2*n := by
  have hsum (k : ℕ) : (∑ i : Fin d, (X i : MvPolynomial (Fin d) ℂ)^k).totalDegree ≤ k :=
    totalDegree_finsetSum_le (fun _ _ => by simp)
  unfold form
  apply (totalDegree_sub _ _).trans (max_le _ _)
  · apply (totalDegree_mul _ _).trans
    rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin d) ℂ) 2, totalDegree_C, zero_add]
    exact hsum (2*n)
  · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hsum n))

private lemma slice_degree_ge (n : ℕ) (hn : 0 < n) :
    2*n ≤ (twoVariableSlice n).totalDegree := by
  let v (i : Fin 2) : Polynomial ℂ := if i = 1 then Polynomial.X else 0
  have hv (i : Fin 2) : (v i).natDegree ≤ 1 := by dsimp [v]; split_ifs <;> simp
  have h := natDegree_aeval_affine v hv (twoVariableSlice n)
  have ev : aeval v (twoVariableSlice n) = (Polynomial.X ^ n - 1)^2 := by
    simp [twoVariableSlice, v, zero_pow hn.ne']
  rw [ev, Polynomial.natDegree_pow, ← Polynomial.C_1 (R := ℂ), Polynomial.natDegree_X_pow_sub_C] at h
  exact h

theorem form_degree (m n : ℕ) (hn : 0 < n) : (form (4+m) n).totalDegree = 2*n := by
  apply (form_degree_le _ _).antisymm
  have h := totalDegree_aeval_affine (sliceVariables m) (slice_affine m) (form (4+m) n)
  rw [aeval_form_slice m n hn] at h
  exact (slice_degree_ge n hn).trans h

theorem form_irreducible (m n : ℕ) (hn : 0 < n) : Irreducible (form (4+m) n) := by
  apply irreducible_of_aeval_affine _ (sliceVariables m) (slice_affine m)
  · apply (totalDegree_aeval_affine _ (slice_affine m) _).antisymm
    rw [aeval_form_slice m n hn, form_degree m n hn]
    exact slice_degree_ge n hn
  · rw [aeval_form_slice m n hn]
    exact plane_slice_irreducible n hn

private theorem no_linear_product {σ : Type*} {f : MvPolynomial σ ℂ}
    (hi : Irreducible f) (hd : f.totalDegree ≠ 1) :
    ¬ ∃ l : List (MvPolynomial σ ℂ), (∀ g ∈ l, g.totalDegree = 1) ∧ l.prod = f := by
  rintro ⟨l, hl, rfl⟩
  cases l with
  | nil => exact hi.not_isUnit isUnit_one
  | cons a t =>
    have ha := hl a (List.mem_cons_self)
    cases t with
    | nil => exact hd (by simpa using ha)
    | cons b s =>
      have hb := hl b (by simp)
      rcases hi.isUnit_or_isUnit (show (a::b::s).prod = a*(b*s.prod) by simp) with h | h
      · have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
        omega
      · have h' := isUnit_of_mul_isUnit_left h
        have := (isUnit_iff_totalDegree_of_isReduced.mp h').2
        omega

end OMA.S_mo_468166

open OMA.S_mo_468166 in
theorem OMA.solution : type_of% @OMA.S_mo_468166.main := by
  intro m n hn s
  cases s
  · simpa using no_linear_product (form_irreducible m n hn) (by rw [form_degree m n hn]; omega)
  · apply no_linear_product
    · change Irreducible (-form (4+m) n)
      rw [← neg_one_mul, irreducible_isUnit_mul (by simp : IsUnit (-1 : MvPolynomial (Fin (4+m)) ℂ))]
      exact form_irreducible m n hn
    · simp [MvPolynomial.totalDegree_neg, form_degree m n hn]
