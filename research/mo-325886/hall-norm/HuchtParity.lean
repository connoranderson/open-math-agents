import HuchtIndices

namespace HuchtParity
open Matrix Finset
variable {R : Type*} [CommRing R]

/-- The signed hook array has only two mixed-parity blocks. The second is
the transpose of the first. Coordinates of X start at zero. -/
def crossHook (X : ℕ → ℕ → R) (a b : ℕ) : R :=
  if a%2=b%2 then 0 else if a%2=0 then X (a/2) (b/2) else X (b/2) (a/2)

@[simp] lemma cross_ee (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a) (2*b) = 0 := by
  simp [crossHook]
@[simp] lemma cross_oo (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a+1) (2*b+1) = 0 := by
  simp [crossHook,Nat.add_mod]
@[simp] lemma cross_eo (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a) (2*b+1) = X a b := by
  simp [crossHook,Nat.add_mod,show (2*b+1)/2=b by omega]
@[simp] lemma cross_oe (X : ℕ → ℕ → R) (a b : ℕ) : crossHook X (2*a+1) (2*b) = X b a := by
  simp [crossHook,Nat.add_mod,show (2*a+1)/2=a by omega]

/-- A nonzero permutation monomial must match the row and column colors. -/
theorem det_zero_of_color_card_ne {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J R) (p q : J → Prop) [DecidablePred p] [DecidablePred q]
    (off : ∀ i j, ¬(p i ↔ q j) → M i j=0)
    (hne : Fintype.card {i // p i} ≠ Fintype.card {j // q j}) : M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have miss : ∃ j, ¬(p (σ j) ↔ q j) := by
    by_contra! matched
    exact hne (Fintype.card_congr (σ.subtypeEquiv fun i => (matched i).symm)).symm
  obtain ⟨j,hj⟩ := miss
  have z : (∏ i, M (σ i) i)=0 := Finset.prod_eq_zero (Finset.mem_univ j) (off _ _ hj)
  rw [z,smul_zero]

theorem cross_det_zero {J : Type*} [Fintype J] [DecidableEq J]
    (X : ℕ → ℕ → R) (a b : J → ℕ)
    (mismatch : Fintype.card {i // a i%2=0} ≠ Fintype.card {j // b j%2=1}) :
    (Matrix.of fun i j => crossHook X (a i) (b j)).det = 0 := by
  apply det_zero_of_color_card_ne _ _ _ _ mismatch
  intro i j h
  have eq : a i%2=b j%2 := by omega
  simp [crossHook,eq]

/-- Squaring removes the signs of independent row and column reindexings. -/
theorem det_submatrix_sq {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (M : Matrix K K R) (r c : J ≃ K) : (M.submatrix r c).det^2 = M.det^2 := by
  let σ := r.symm.trans c
  have eq : M.submatrix r c = (M.submatrix id σ).submatrix r r := by
    ext i j
    simp [Matrix.submatrix_apply,σ]
  rw [eq]
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_permute',mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

/-- Frobenius minors with matching color counts split into two squared
Cauchy minors, independently of the original order of the arm and leg lists. -/
theorem cross_det_sq {J α β : Type*} [Fintype J] [Fintype α] [Fintype β]
    [DecidableEq J] [DecidableEq α] [DecidableEq β]
    (X : ℕ → ℕ → R) (arms legs : J → ℕ) (r c : α ⊕ β ≃ J)
    (a b : α → ℕ) (u v : β → ℕ)
    (re : ∀ i, arms (r (.inl i)) = 2*a i) (ro : ∀ i, arms (r (.inr i)) = 2*v i+1)
    (co : ∀ i, legs (c (.inl i)) = 2*b i+1) (ce : ∀ i, legs (c (.inr i)) = 2*u i) :
    (Matrix.of fun i j => crossHook X (arms i) (legs j)).det^2 =
      (Matrix.of fun i j => X (a i) (b j)).det^2 * (Matrix.of fun i j => X (u i) (v j)).det^2 := by
  let M := Matrix.of fun i j => crossHook X (arms i) (legs j)
  let A := Matrix.of fun i j => X (a i) (b j)
  let B := Matrix.of fun i j => X (u i) (v j)
  have blocks : M.submatrix r c = Matrix.fromBlocks A 0 0 B.transpose := by
    ext i j
    cases i <;> cases j <;> simp [M,A,B,re,ro,co,ce]
  change M.det^2 = A.det^2*B.det^2
  rw [←det_submatrix_sq M r c,blocks]
  simp [mul_pow]

/-- Product of squared weights after splitting a balanced diagram into
two independent minors. -/
theorem weighted_product (p : Balanced) (q x y : R) :
    q^(degree p.val)*(x*y)^2 =
      ((q^2)^(degree (blocks p).1.val)*x^2) * ((q^2)^(degree (blocks p).2.val)*y^2) := by
  rw [degree_blocks,pow_mul,pow_add,mul_pow]
  ring

end HuchtParity
#print axioms HuchtParity.cross_det_zero
#print axioms HuchtParity.cross_det_sq
#print axioms HuchtParity.weighted_product
