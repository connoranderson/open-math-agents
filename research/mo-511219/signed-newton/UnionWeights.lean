import BooleanDiff

/-! Degree on the Boolean lattice under pointwise multiplication. -/
open Finset
namespace BooleanUnionWeights
variable {α : Type*} [DecidableEq α]
def zeta (w : Finset α→ℤ) (S:Finset α) := ∑A∈S.powerset,w A

def join (w v : Finset α→ℤ) (S:Finset α) : ℤ :=
  ∑p∈(S.powerset ×ˢ S.powerset).filter (fun p=>p.1∪p.2=S), w p.1*v p.2

theorem zeta_join (w v : Finset α→ℤ) (S:Finset α) :
    zeta (join w v) S=zeta w S*zeta v S := by
  classical
  unfold zeta join
  rw [sum_sigma',sum_mul_sum,←sum_product']
  refine sum_bij' (fun p _=>p.2) (fun p _=>⟨p.1∪p.2,p⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,p⟩ h
    obtain ⟨a,p⟩:=mem_sigma.mp h
    obtain ⟨m,_⟩:=mem_filter.mp p
    obtain ⟨l,r⟩:=mem_product.mp m
    exact mem_product.mpr ⟨mem_powerset.mpr ((mem_powerset.mp l).trans (mem_powerset.mp a)),
      mem_powerset.mpr ((mem_powerset.mp r).trans (mem_powerset.mp a))⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨l,r⟩:=mem_product.mp h
    exact mem_sigma.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp l) (mem_powerset.mp r)),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩,rfl⟩⟩
  · rintro ⟨A,p⟩ h
    have eq:= (mem_filter.mp (mem_sigma.mp h).2).2
    change (⟨p.1∪p.2,p⟩ : Σ_:Finset α,Finset α×Finset α)=⟨A,p⟩
    rw [eq]
  · intro _ _;rfl
  · intro _ _;rfl

theorem inject {w v : Finset α→ℤ} (eq : ∀S,zeta w S=zeta v S) (S:Finset α) : w S=v S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have m : S∈S.powerset:=mem_powerset.mpr Subset.rfl
    have ew:=Finset.add_sum_erase S.powerset w m
    have ev:=Finset.add_sum_erase S.powerset v m
    have sub : (∑a∈S.powerset.erase S,w a)=∑a∈S.powerset.erase S,v a := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨ne,h⟩:=mem_erase.mp ha
      exact ih A (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h,ne⟩)
    have h:=eq S
    unfold zeta at h
    omega

theorem diff_zeta (w : Finset α→ℤ) (S:Finset α) : BooleanDiff.diff (zeta w) S=w S :=
  inject (fun A=>BooleanDiff.inversion (zeta w) A) S

def bounded (r : ℕ) (f : Finset α→ℤ) : Prop :=
  ∀S, r<S.card → BooleanDiff.diff f S=0

theorem bounded_zeta {r : ℕ} (w:Finset α→ℤ) (h : ∀S,r<S.card→w S=0) : bounded r (zeta w) := by
  intro S big
  rw [diff_zeta,h S big]

omit [DecidableEq α] in
theorem bounded_add {r : ℕ} {u v:Finset α→ℤ} (h : bounded r u) (j : bounded r v) :
    bounded r (fun S=>u S+v S) := by
  intro S big;rw [BooleanDiff.add,h S big,j S big,add_zero]

omit [DecidableEq α] in
theorem bounded_scale {r : ℕ} {u:Finset α→ℤ} (h : bounded r u) (c : ℤ) : bounded r (fun S=>c*u S) := by
  intro S big
  have e : BooleanDiff.diff (fun A=>c*u A) S=c*BooleanDiff.diff u S := by
    unfold BooleanDiff.diff
    rw [mul_sum]
    apply sum_congr rfl;intro A _;ring
  rw [e,h S big,mul_zero]

theorem bounded_mul {r s : ℕ} {u v : Finset α→ℤ} (h : bounded r u) (j : bounded s v) :
    bounded (r+s) (fun S=>u S*v S) := by
  let w:=BooleanDiff.diff u
  let z:=BooleanDiff.diff v
  have spec : (fun S=>u S*v S)=zeta (join w z) := by
    funext S;rw [zeta_join];exact (congrArg₂ (·*·) (BooleanDiff.inversion u S) (BooleanDiff.inversion v S)).symm
  rw [spec]
  apply bounded_zeta
  intro S big;apply sum_eq_zero
  rintro ⟨A,B⟩ mark
  obtain ⟨_,ab⟩:=mem_filter.mp mark
  change A∪B=S at ab
  have le:=card_union_le A B
  rw [ab] at le
  rcases (by omega : r<A.card ∨ s<B.card) with x|x
  · change BooleanDiff.diff u A*_=0;rw [h A x,zero_mul]
  · change _*BooleanDiff.diff v B=0;rw [j B x,mul_zero]

end BooleanUnionWeights
#print axioms BooleanUnionWeights.bounded_mul
