import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Erdos101Quartic
open Finset

def oddPrimesThrough (y : ℕ) : Finset ℕ :=
  (range (y+1)).filter (fun p => p.Prime ∧ 2 < p)

private theorem inverse_squares (y : ℕ) :
    (∑ s ∈ Icc 1 y, ((s:ℝ)⁻¹)^2) ≤ 2 - (y:ℝ)⁻¹ := by
  induction y with
  | zero => simp
  | succ y ih =>
    by_cases hy : y=0
    · subst y
      norm_num
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have hpos : 0 < (y:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy
    have unit : (((y:ℝ)+1)⁻¹)^2 ≤ (y:ℝ)⁻¹-((y:ℝ)+1)⁻¹ := by
      field_simp
      nlinarith
    linarith

private theorem harmonic_all (y : ℕ) :
    (harmonic y : ℝ) ≤ 2 * ∏ p ∈ (range (y+1)).filter Nat.Prime, (1+(p:ℝ)⁻¹) := by
  classical
  let P := (range (y+1)).filter Nat.Prime
  let T := Icc 1 y ×ˢ P.powerset
  let code := fun q : ℕ×Finset ℕ => q.1^2 * ∏ p ∈ q.2, p
  have incl : Icc 1 y ⊆ T.image code := by
    intro n hn
    obtain ⟨hpos,hle⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,hprod,hsq⟩ := Nat.sq_mul_squarefree_of_pos hpos
    have ba : b^2 ≤ n := by rw [←hprod]; exact Nat.le_mul_of_pos_right _ ha
    have aa : a ≤ n := by rw [←hprod]; exact Nat.le_mul_of_pos_left _ (pow_pos hb _)
    have mem : a.primeFactors⊆P := by
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega),
        Nat.prime_of_mem_primeFactors hp⟩
    refine mem_image.mpr ⟨(b,a.primeFactors),mem_product.mpr ⟨mem_Icc.mpr ⟨hb,?_⟩,mem_powerset.mpr mem⟩,?_⟩
    · exact (Nat.le_self_pow (by decide : 2≠0) _).trans (ba.trans hle)
    · simpa [code,Nat.prod_primeFactors_of_squarefree hsq] using hprod
  have decomp :
      (∑ v ∈ T, ((code v:ℕ):ℝ)⁻¹) =
      (∑ s ∈ Icc 1 y, ((s:ℝ)⁻¹)^2) * ∏ p ∈ P, (1+(p:ℝ)⁻¹) := by
    rw [Finset.prod_one_add,Finset.sum_mul]
    simp only [T,Finset.sum_product,code,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,
      mul_inv_rev,inv_pow,←Finset.prod_inv_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro t ht
    ring
  calc
    (harmonic y : ℝ) = ∑ n ∈ Icc 1 y,(n:ℝ)⁻¹ := by simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ ∑ n ∈ T.image code,(n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
    _ ≤ ∑ v ∈ T,((code v:ℕ):ℝ)⁻¹ := sum_image_le_of_nonneg (by intros; positivity)
    _ = _ := decomp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
      · exact (inverse_squares y).trans (sub_le_self _ (by positivity))
      · exact Finset.prod_nonneg (fun _ _ => by positivity)

/-- Removing the prime 2 and summing the square part of each integer costs a
factor of at most 3 in the finite harmonic-to-Euler-product comparison. -/
theorem harmonic_prime_gain (y : ℕ) (hy : 2≤y) :
    (harmonic y : ℝ)/3 ≤ ∏ p ∈ oddPrimesThrough y, (1+(p:ℝ)⁻¹) := by
  let P := oddPrimesThrough y
  have h2 : 2∉P := by simp [P,oddPrimesThrough]
  have split : (range (y+1)).filter Nat.Prime = insert 2 P := by
    ext p
    simp only [mem_filter,mem_range,mem_insert,P,oddPrimesThrough]
    constructor
    · rintro ⟨hlt,hp⟩
      by_cases e : p=2
      · exact Or.inl e
      · exact Or.inr ⟨hlt,hp,by have := hp.two_le; omega⟩
    · rintro (rfl|⟨hlt,hp,_⟩)
      · exact ⟨by omega,Nat.prime_two⟩
      · exact ⟨hlt,hp⟩
  have h := harmonic_all y
  rw [split,prod_insert h2] at h
  change _ ≤ ∏ p∈P,(1+(p:ℝ)⁻¹)
  norm_num at h
  linarith

end Erdos101Quartic
#print axioms Erdos101Quartic.harmonic_prime_gain
