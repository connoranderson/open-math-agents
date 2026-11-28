import Sphere
import Modular

namespace Erdos142Sphere
open Finset

/-- One upper digit may have a convex charge with linear stretches. Positions of charge above the target are absent. Strict
convexity on the lower coordinates forces their midpoint triple to be constant,
after which only three-term progressions in a level of the upper charge matter. -/
theorem weak_sparse_pack (qs : List ℕ) (q e k w : ℕ) (f : ℕ→ℕ)
    (he : qs.all (fun u => decide (Even u)) = true)
    (hJ : ∀ a<q, ∀ b<q, ∀ c<q, a+c=b+b → f a≤e → f b≤e → f c≤e → 2*f b≤f a+f c)
    (hlevel : ∀ a<q, ∀ b<q, ∀ c<q, a+c=b+b → f a≤e → f b≤e → f c≤e → f a=f b → f b=f c → a=c)
    (hk : (∑ x∈range q, if f x≤e then (row qs e)[e-f x]'(by omega) else 0)=k)
    (hw : (q-1)*radix qs+(radix qs-1)/2≤w) : Erdos142Nroot.Pack k w := by
  let M := radix qs
  let piece (x : ℕ) := if f x≤e then
      (layer qs (e-f x)).image (fun u => x*M+u) else ∅
  let A := (range q).biUnion piece
  have decomp {x z : ℕ} : z∈piece x ↔ f x≤e ∧ ∃ u∈layer qs (e-f x), x*M+u=z := by
    by_cases h : f x≤e <;> simp [piece,h]
  have memA {z : ℕ} : z∈A ↔ ∃ x<q, f x≤e ∧ ∃ u∈layer qs (e-f x), x*M+u=z := by
    simp only [A,mem_biUnion,mem_range,decomp]
  have dis : ((range q : Finset ℕ) : Set ℕ).PairwiseDisjoint piece := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,u,hu,eu⟩ := decomp.mp hz
    obtain ⟨_,v,hv,ev⟩ := decomp.mp hz'
    have h₁ : 2*u<M := twice_lt_radix hu
    have h₂ : 2*v<M := twice_lt_radix hv
    exact hxy (separate_digits (by omega) (by omega) (eu.trans ev.symm)).1
  refine ⟨A,?_,?_,?_⟩
  · change ((range q).biUnion piece).card=k
    rw [card_biUnion dis,←hk]
    apply sum_congr rfl
    intro x hx
    by_cases h : f x≤e
    · simp only [piece,if_pos h,row_spec]
      exact card_image_of_injective _ (fun u v huv => Nat.add_left_cancel huv)
    · simp [piece,h]
  · intro z hz
    obtain ⟨x,hx,_,u,hu,rfl⟩ := memA.mp hz
    have h₁ : 2*u<M := twice_lt_radix hu
    apply le_trans _ hw
    exact Nat.add_le_add (Nat.mul_le_mul_right M (by omega)) (by dsimp [M] at h₁; omega)
  · apply threeAPFree_iff_eq_right.mpr
    intro a ha b hb c hc h
    obtain ⟨x,hx,hxf,u,hu,rfl⟩ := memA.mp ha
    obtain ⟨y,hy,hyf,v,hv,rfl⟩ := memA.mp hb
    obtain ⟨z,hz,hzf,t,ht,rfl⟩ := memA.mp hc
    have h₁ : 2*u<M := twice_lt_radix hu
    have h₂ : 2*v<M := twice_lt_radix hv
    have h₃ : 2*t<M := twice_lt_radix ht
    have sep := separate_digits (x:=x+z) (y:=y+y) (a:=u+t) (b:=v+v) (r:=M)
       (by omega) (by omega) (by simpa only [add_mul] using
         (show (x*M+z*M)+(u+t)=(y*M+y*M)+(v+v) by omega))
    have allEven : ∀ a∈qs, Even a := by simpa using he
    have top := hJ x hx y hy z hz sep.1 hxf hyf hzf
    have bot := midpoint_layers qs allEven hu hv ht sep.2
    have ut := bot.2 (by omega)
    have uv : u=v := by omega
    subst t
    subst v
    have unique {i j u : ℕ} (hu : u∈layer qs i) (hu' : u∈layer qs j) : i=j := by
      have hi := (midpoint_layers qs allEven hu hu hu' rfl).1
      have hj := (midpoint_layers qs allEven hu' hu' hu rfl).1
      omega
    have xy := unique hu hv
    have yz := unique hv ht
    rw [hlevel x hx y hy z hz sep.1 hxf hyf hzf (by omega) (by omega)]

end Erdos142Sphere
#print axioms Erdos142Sphere.weak_sparse_pack
