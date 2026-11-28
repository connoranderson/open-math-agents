import Mathlib

/-! The planar Jamison--Brouwer--Schrijver blocking bound, by the polynomial
method. Each product of linear factors has vanishing plane sum below total
degree 2(q-1). See DOI 10.1016/0097-3165(78)90013-4. -/

namespace Erdos142Cyclic
open Finset

private lemma low_moment {K α : Type*} [Field K] [Fintype K] (H : Finset α)
    (f g : α→K) (i j : ℕ) (hsmall : i+j+H.card<2*(Fintype.card K-1)) :
    ∑ x : K, ∑ y : K, x^i*y^j*∏ h∈H, (1-f h*x-g h*y) = 0 := by
  classical
  induction H using Finset.induction_on generalizing i j with
  | empty =>
    simp only [prod_empty,mul_one,card_empty,Nat.add_zero] at *
    simp_rw [← mul_sum]
    rw [← sum_mul]
    by_cases h : i < Fintype.card K-1
    · rw [FiniteField.sum_pow_lt_card_sub_one K i h,zero_mul]
    · rw [FiniteField.sum_pow_lt_card_sub_one K j (by omega),mul_zero]
  | @insert z H hz ih =>
    rw [card_insert_of_notMem hz] at hsmall
    simp only [prod_insert hz]
    have expand (x y : K) : x^i*y^j*((1-f z*x-g z*y)*∏ h∈H,(1-f h*x-g h*y)) =
        x^i*y^j*(∏ h∈H,(1-f h*x-g h*y)) -
        f z*(x^(i+1)*y^j*(∏ h∈H,(1-f h*x-g h*y))) -
        g z*(x^i*y^(j+1)*(∏ h∈H,(1-f h*x-g h*y))) := by ring
    simp_rw [expand, sum_sub_distrib, ← mul_sum]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih i (j+1) (by omega)]
    ring

theorem affine_plane_blocking {K : Type*} [Field K] [Fintype K]
    (H : Finset (K×K))
    (hit : ∀ a b t : K, a≠0 ∨ b≠0 → ∃ z∈H, a*z.1+b*z.2=t) :
    2*(Fintype.card K-1)+1≤H.card := by
  classical
  obtain ⟨o,ho,_⟩ := hit 1 0 0 (Or.inl one_ne_zero)
  let f (z : K×K) := z.1-o.1
  let g (z : K×K) := z.2-o.2
  have van (x y : K) (hxy : x≠0 ∨ y≠0) :
      (∏ z∈H.erase o, (1-f z*x-g z*y)) = 0 := by
    obtain ⟨z,hz,he⟩ := hit x y (1+x*o.1+y*o.2) hxy
    have hz' : z≠o := by
      rintro rfl
      apply (one_ne_zero : (1:K) ≠ 0)
      linear_combination -he
    apply prod_eq_zero (mem_erase.mpr ⟨hz',hz⟩)
    dsimp only [f,g]
    linear_combination -he
  have at_all (x y : K) : (∏ z∈H.erase o, (1-f z*x-g z*y)) =
      (if x=0 then (if y=0 then 1 else 0) else 0) := by
    by_cases hx : x=0
    · subst x
      by_cases hy : y=0
      · subst y; simp
      · rw [van _ _ (Or.inr hy)]
        simp [hy]
    · simp [hx,van _ _ (Or.inl hx)]
  by_contra! bad
  have hc := card_erase_add_one ho
  have hm := low_moment (H.erase o) f g 0 0 (by omega)
  simp only [pow_zero, mul_one, one_mul, at_all] at hm
  simp at hm

end Erdos142Cyclic
#print axioms Erdos142Cyclic.affine_plane_blocking
