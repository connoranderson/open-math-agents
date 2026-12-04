import LocalField
import Mathlib.Data.Nat.GCD.BigOperators

namespace Erdos101Quartic
open Finset

private def combine {m n : ℕ} (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (t : ResidueQuad m × ResidueQuad n) : ResidueQuad (m*n) :=
  (e.symm (t.1.1,t.2.1), e.symm (t.1.2.1,t.2.2.1),
   e.symm (t.1.2.2.1,t.2.2.2.1), e.symm (t.1.2.2.2,t.2.2.2.2))

private theorem combine_inj {m n : ℕ} (e : ZMod (m*n) ≃+* ZMod m × ZMod n) :
    Function.Injective (combine e) := by
  rintro ⟨⟨a,b,c,d⟩,⟨u,v,w,z⟩⟩ ⟨⟨a',b',c',d'⟩,⟨u',v',w',z'⟩⟩ he
  simp only [combine,Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq] at he ⊢
  tauto

private theorem combine_good {m n : ℕ} (e : ZMod (m*n) ≃+* ZMod m × ZMod n)
    (q : ResidueQuad m) (r : ResidueQuad n) (hq : residueGood q) (hr : residueGood r) :
    residueGood (combine e (q,r)) := by
  rcases q with ⟨a,b,c,d⟩
  rcases r with ⟨u,v,w,z⟩
  constructor
  · apply e.injective
    simp only [combine,map_add,map_zero,RingEquiv.apply_symm_apply]
    exact Prod.ext hq.1 hr.1
  · apply e.injective
    simp only [combine,map_add,map_pow,map_neg,map_ofNat,RingEquiv.apply_symm_apply]
    exact Prod.ext hq.2 hr.2

/-- Assemble four-coordinate solutions prime by prime. Every Cartesian pair
gives a distinct solution because the CRT map is a ring equivalence. -/
theorem residue_crt (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∃ S : Finset (ResidueQuad (∏ p ∈ P,p)),
      S.card = ∏ p ∈ P,p*(p+1) ∧ ∀ q∈S, residueGood q := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨{0},card_singleton _,fun q _ => ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  | @insert p P hn ih =>
    have hprime := hp p (mem_insert_self _ _)
    have hP : ∀ q∈P, q.Prime ∧ 2 < q := fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨A,ha,hga⟩ := residue_field p hprime.1 hprime.2
    obtain ⟨B,hb,hgb⟩ := ih hP
    have cop : p.Coprime (∏ q ∈ P,q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hprime.1 (hP q hq).1).mpr (fun he => hn (he ▸ hq)))
    let e := ZMod.chineseRemainder cop
    rw [prod_insert hn,prod_insert hn]
    refine ⟨(A ×ˢ B).image (combine e),?_,?_⟩
    · rw [card_image_of_injective _ (combine_inj e),card_product,ha,hb]
    · intro q hq
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hq
      obtain ⟨h₁,h₂⟩ := mem_product.mp hab
      exact combine_good e a b (hga _ h₁) (hgb _ h₂)

end Erdos101Quartic
#print axioms Erdos101Quartic.residue_crt
