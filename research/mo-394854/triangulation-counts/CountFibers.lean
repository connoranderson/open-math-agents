import Mathlib

/-! # Congruence-constrained weighted compositions for the lattice-polytope count -/

namespace PolytopeCount

variable {ι A : Type*} [Fintype ι] [AddCommMonoid A]

def weight (w x : ι → ℕ) : ℕ := ∑ i, w i * x i

def charge (a : ι → A) (x : ι → ℕ) : A := ∑ i, x i • a i

abbrev Digits (m : ι → ℕ) := (i : ι) → Fin (m i)

def liftDigits {m : ι → ℕ} (r : Digits m) : ι → ℕ := fun i => r i

def reconstruct (m : ι → ℕ) (r : Digits m) (k : ι → ℕ) : ι → ℕ :=
  fun i => k i * m i + r i

def coordinates (m : ι → ℕ) (hm : ∀ i, 0 < m i) : (ι → ℕ) ≃ Digits m × (ι → ℕ) where
  toFun x := (fun i => ⟨x i % m i, Nat.mod_lt _ (hm i)⟩, fun i => x i / m i)
  invFun p := reconstruct m p.1 p.2
  left_inv x := by funext i; exact Nat.div_add_mod' _ _
  right_inv := by
    rintro ⟨r,k⟩
    apply Prod.ext
    · funext i
      apply Fin.ext
      simp [reconstruct, Nat.add_mod, Nat.mod_eq_of_lt (r i).isLt]
    · funext i
      simp [reconstruct, Nat.mul_comm (k i) (m i), Nat.mul_add_div (hm i),
        Nat.div_eq_of_lt (r i).isLt]

theorem weight_reconstruct {w m : ι → ℕ} {P : ℕ} (hw : ∀ i, w i * m i = P)
    (r : Digits m) (k : ι → ℕ) :
    weight w (reconstruct m r k) = weight w (liftDigits r) + P * ∑ i, k i := by
  simp only [weight, reconstruct, liftDigits, Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw i]
  ring

theorem charge_reconstruct {a : ι → A} {m : ι → ℕ} (ha : ∀ i, m i • a i = 0)
    (r : Digits m) (k : ι → ℕ) :
    charge a (reconstruct m r k) = charge a (liftDigits r) := by
  apply Finset.sum_congr rfl
  intro i _
  change (k i * m i + (r i).val) • a i = (r i).val • a i
  rw [add_nsmul, Nat.mul_comm, mul_nsmul, ha, nsmul_zero, zero_add]

def fiberEquiv (w m : ι → ℕ) (a : ι → A) (P N : ℕ) (b : A)
    (hm : ∀ i, 0 < m i) (hw : ∀ i, w i * m i = P) (ha : ∀ i, m i • a i = 0) :
    {x : ι → ℕ // weight w x = N ∧ charge a x = b} ≃
      {p : Digits m × (ι → ℕ) //
        weight w (liftDigits p.1) + P * ∑ i, p.2 i = N ∧ charge a (liftDigits p.1) = b} :=
  (coordinates m hm).subtypeEquiv fun x => by
    have h := (coordinates m hm).left_inv x
    change reconstruct m ((coordinates m hm) x).1 ((coordinates m hm) x).2 = x at h
    exact and_congr
      (show weight w x = N ↔ _ from by
        conv_lhs => rw [← h, weight_reconstruct hw])
      (show charge a x = b ↔ _ from by
        conv_lhs => rw [← h, charge_reconstruct ha])

noncomputable def compositionEquiv (n : ℕ) [DecidableEq ι] :
    {k : ι → ℕ // ∑ i, k i = n} ≃ ↥(Finset.univ.finsuppAntidiag n : Finset (ι →₀ ℕ)) where
  toFun k := ⟨Finsupp.equivFunOnFinite.symm k.val, by simpa using k.prop⟩
  invFun k := ⟨fun i => k.val i, (Finset.mem_finsuppAntidiag.mp k.prop).1⟩
  left_inv k := by ext i; simp
  right_inv k := by ext i; simp

theorem card_compositions (n : ℕ) :
    Nat.card {k : ι → ℕ // ∑ i, k i = n} = (Fintype.card ι).multichoose n := by
  classical
  rw [Nat.card_congr (compositionEquiv n), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

def admissible {R : Type*} (Q : R → ℕ) (B : R → Prop) (P N : ℕ) (r : R) : Prop :=
  B r ∧ Q r ≤ N ∧ P ∣ (N - Q r)

instance {R : Type*} (Q : R → ℕ) (B : R → Prop) [DecidablePred B]
    (P N : ℕ) : DecidablePred (admissible Q B P N) := fun r =>
  inferInstanceAs (Decidable (B r ∧ Q r ≤ N ∧ P ∣ (N - Q r)))

def splitDigits {R : Type*} (Q : R → ℕ) (B : R → Prop) (P N : ℕ) (hP : 0 < P) :
    {p : R × (ι → ℕ) // Q p.1 + P * ∑ i, p.2 i = N ∧ B p.1} ≃
      (r : {r : R // admissible Q B P N r}) ×
        {k : ι → ℕ // ∑ i, k i = (N-Q r.val)/P} where
  toFun p := by
    rcases p with ⟨⟨r,k⟩,h,hB⟩
    change Q r + P * ∑ i, k i = N at h
    have hs : N - Q r = P * ∑ i, k i := by omega
    refine ⟨⟨r,hB,by omega,⟨∑ i, k i,hs⟩⟩,k,?_⟩
    simp only [hs, Nat.mul_div_cancel_left _ hP]
  invFun p := by
    rcases p with ⟨⟨r,hB,hle,hd⟩,k,hk⟩
    refine ⟨⟨r,k⟩,?_,hB⟩
    change Q r + P * ∑ i, k i = N
    change ∑ i, k i = (N - Q r) / P at hk
    rw [hk, Nat.mul_div_cancel' hd]
    omega
  left_inv := by rintro ⟨⟨r,k⟩,h,hB⟩; rfl
  right_inv := by rintro ⟨⟨r,hB,hle,hd⟩,k,hk⟩; rfl

theorem card_weighted_congruence [DecidableEq ι] [DecidableEq A]
    (w m : ι → ℕ) (a : ι → A) (P N : ℕ) (b : A) (hP : 0 < P)
    (hm : ∀ i, 0 < m i) (hw : ∀ i, w i * m i = P) (ha : ∀ i, m i • a i = 0) :
    Nat.card {x : ι → ℕ // weight w x = N ∧ charge a x = b} =
       ∑ r : {r : Digits m // admissible (fun v => weight w (liftDigits v))
         (fun v => charge a (liftDigits v) = b) P N r},
         (Fintype.card ι).multichoose ((N - weight w (liftDigits r.val)) / P) := by
  classical
  let Q (r : Digits m) := weight w (liftDigits r)
  let B (r : Digits m) := charge a (liftDigits r) = b
  let e := (fiberEquiv w m a P N b hm hw ha).trans (splitDigits Q B P N hP)
  have hfinite (n : ℕ) : Finite {k : ι → ℕ // ∑ i, k i = n} :=
    Finite.of_equiv _ (compositionEquiv n).symm
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro r _
  exact card_compositions _

end PolytopeCount

#print axioms PolytopeCount.fiberEquiv
#print axioms PolytopeCount.card_compositions
#print axioms PolytopeCount.card_weighted_congruence
