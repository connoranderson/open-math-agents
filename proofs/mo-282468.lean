import OMAStatements.S_mo_282468

/-!
The coefficient in degree (matrix size) times (input degree) of the first
determinant is det I. Its nonzero determinant therefore gives a finite
quotient of the scalar polynomial ring. Lift a solution of the finite linear
system modulo the determinant and use adj(A) A = det(A) I to absorb the
residual matrix. The finite degree search covers both the monic and arbitrary
nonzero output versions.
-/

namespace OMA.S_mo_282468
open Polynomial Matrix Finset

private lemma det_ne_zero {K : Type*} [Field K] {n : ℕ} {A : (Sq n K)[X]}
    (hA : A.Monic) : (asMatrix A).det≠0 := by
  classical
  let m := asMatrix A
  let d := A.natDegree
  have hdeg (i j) : (m i j).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [m,asMatrix,coeff_eq_zero_of_natDegree_lt hk]
  have hcoeff : A.coeff d=1 := hA
  have ht : m.det.coeff (Fintype.card (Fin (n+1))*d) = (1 : Sq n K).det := by
    simp only [Matrix.det_apply,finsetSum_coeff, coeff_smul]
    apply sum_congr rfl
    intro σ _
    congr 1
    rw [← Finset.card_univ, coeff_prod_of_natDegree_le _ _ _ (fun i _ => hdeg (σ i) i)]
    simp [m,asMatrix,hcoeff]
  intro h
  rw [show m.det=0 from h] at ht
  simp at ht

private lemma feasible_iff {K : Type*} [Field K] {n : ℕ} (A B p : (Sq n K)[X]) :
    feasible A B p ↔ ∃ U V, p=U*A+V*B := by
  classical
  let a := asMatrix A
  let b := asMatrix B
  let z := asMatrix p
  let π : Sq n (K[X]) →+* Sq n (Residue A) := (AdjoinRoot.mk a.det).mapMatrix
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨U,hU⟩ : ∃ U : Sq n (K[X]), π U=u := by
      choose U hU using (fun i j => AdjoinRoot.mk_surjective (u i j))
      exact ⟨U,Matrix.ext hU⟩
    obtain ⟨V,hV⟩ : ∃ V : Sq n (K[X]), π V=v := by
      choose V hV using (fun i j => AdjoinRoot.mk_surjective (v i j))
      exact ⟨V,Matrix.ext hV⟩
    change π z = u*π a + v*π b at h
    have hk : π (z-(U*a+V*b))=0 := by simp [h,hU,hV]
    have hd (i j) : a.det ∣ (z-(U*a+V*b)) i j := AdjoinRoot.mk_eq_zero.mp
      (congrArg (fun M : Sq n (Residue A) => M i j) hk)
    choose t hT using hd
    have hT' : z-(U*a+V*b)=a.det • (Matrix.of t) := Matrix.ext hT
    have hm : z = (U + Matrix.of t * a.adjugate)*a + V*b := by
      rw [add_mul,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
      linear_combination (norm := abel) hT'
    refine ⟨matPolyEquiv (U+Matrix.of t * a.adjugate),matPolyEquiv V,?_⟩
    simpa [z,a,b,asMatrix] using congrArg matPolyEquiv hm
  · rintro ⟨U,V,rfl⟩
    refine ⟨reduce A U,reduce A V,?_⟩
    change π (asMatrix (U*A+V*B)) = π (asMatrix U)*π a + π (asMatrix V)*π b
    rw [show asMatrix (U*A+V*B) = asMatrix U*a+asMatrix V*b by simp [asMatrix,a,b],
      map_add,map_mul,map_mul]

private lemma polynomial_as_candidate {K : Type*} [Field K] {n : ℕ} {p : (Sq n K)[X]}
    (hp : p.Monic) : candidate p.natDegree (fun i => p.coeff i) = p := by
  classical
  apply Polynomial.ext
  intro k
  simp only [candidate,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_monomial]
  by_cases hk : k<p.natDegree
  · have hk' : k≠p.natDegree := hk.ne
    rw [if_neg hk',zero_add,Finset.sum_eq_single (⟨k,hk⟩ : Fin p.natDegree)]
    · simp
    · intro i _ hi
      exact if_neg (fun he => hi (Fin.ext he))
    · simp
  · have hs : (∑ i : Fin p.natDegree, if (i:ℕ)=k then p.coeff i else 0)=0 :=
      sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)
    rw [hs,add_zero]
    by_cases he : k=p.natDegree
    · simpa [he] using hp.symm
    · simp [he,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k)]


/-- Every search vector really represents a monic polynomial of the advertised
degree, including degree zero. -/
lemma candidate_monic_degree {K : Type*} [Field K] {n d : ℕ} (c : Fin d → Sq n K) :
    (candidate d c).Monic ∧ (candidate d c).natDegree=d := by
  classical
  have htail (k : ℕ) (hk : d≤k) :
      (∑ i : Fin d, monomial i (c i)).coeff k=0 := by
    simp only [finsetSum_coeff,coeff_monomial]
    exact sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)
  have hd : (candidate d c).coeff d=1 := by simp [candidate,htail]
  have hdeg : (candidate d c).natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr <| by
    intro k hk
    simp [candidate,coeff_X_pow,htail _ hk.le,hk.ne']
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hdeg hd,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (hd ▸ one_ne_zero)⟩

/-- The same finite coefficient search also solves the optional version where
the nonzero output can have an arbitrary leading coefficient. -/
lemma least_nonzero {K : Type*} [Field K] {n : ℕ} (A B : (Sq n K)[X])
    (hA : A.Monic) (hB : B.Monic) :
    ∃ d ≤ min A.natDegree B.natDegree, ∃ c : Fin (d+1) → Sq n K,
      let p := ∑ i : Fin (d+1), monomial i (c i)
      p≠0 ∧ feasible A B p ∧ p.natDegree=d ∧
        ∀ z : (Sq n K)[X], z≠0 → feasible A B z → d≤z.natDegree := by
  classical
  let P (d : ℕ) := ∃ p : (Sq n K)[X], p≠0 ∧ feasible A B p ∧ p.natDegree=d
  have ha : P A.natDegree := ⟨A,hA.ne_zero,(feasible_iff ..).mpr ⟨1,0,by simp⟩,rfl⟩
  have hb : P B.natDegree := ⟨B,hB.ne_zero,(feasible_iff ..).mpr ⟨0,1,by simp⟩,rfl⟩
  have he : ∃ d, P d := ⟨_,ha⟩
  obtain ⟨p,hp,hmem,hpd⟩ := Nat.find_spec he
  refine ⟨Nat.find he,le_min (Nat.find_min' he ha) (Nat.find_min' he hb),fun i => p.coeff i,?_⟩
  have hrep : (∑ i : Fin (Nat.find he+1), monomial i (p.coeff i))=p := by
    apply Polynomial.ext
    intro k
    simp only [finsetSum_coeff,coeff_monomial]
    by_cases hk : k<Nat.find he+1
    · rw [Finset.sum_eq_single (⟨k,hk⟩ : Fin (Nat.find he+1))]
      · simp
      · intro i _ hi
        exact if_neg (fun h => hi (Fin.ext h))
      · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k)]
      exact sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)
  dsimp only
  rw [hrep]
  exact ⟨hp,hmem,hpd,fun z hz hf => Nat.find_min' he ⟨z,hz,hf,rfl⟩⟩

end OMA.S_mo_282468

open Polynomial OMA.S_mo_282468

theorem OMA.solution : type_of% @OMA.S_mo_282468.main := by
  intro K _ _ n A B hA hB
  classical
  let g := (asMatrix A).det
  have hF : Finite (Residue A) := by
    let : Module.Finite K (AdjoinRoot g) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis (det_ne_zero hA)).basis
    exact Module.finite_of_finite K
  refine ⟨hF,feasible_iff A B,?_⟩
  let P (d : ℕ) := ∃ p : (Sq n K)[X], p.Monic ∧ (∃ U V, p=U*A+V*B) ∧ p.natDegree=d
  have ha : P A.natDegree := ⟨A,hA,⟨1,0,by simp⟩,rfl⟩
  have hb : P B.natDegree := ⟨B,hB,⟨0,1,by simp⟩,rfl⟩
  have he : ∃ d, P d := ⟨_,ha⟩
  obtain ⟨p,hp,hmem,hpd⟩ := Nat.find_spec he
  refine ⟨Nat.find he,le_min (Nat.find_min' he ha) (Nat.find_min' he hb),?_⟩
  rw [← hpd]
  refine ⟨fun i => p.coeff i,?_⟩
  rw [polynomial_as_candidate hp]
  refine ⟨(feasible_iff ..).mpr hmem,hp,rfl,?_⟩
  intro c hc hmemc
  rw [hpd]
  exact Nat.find_min' he ⟨c,hc,hmemc,rfl⟩
