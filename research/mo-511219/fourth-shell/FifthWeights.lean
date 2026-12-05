import BooleanDiff
import NativeShellBounds

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell.Fifth

noncomputable def connectedClass {n : ℕ} (T : Tri n) (r j : ℕ) :=
  ((T.val.powersetCard r).filter (fun S=>linked T S ∧ h T S=j)).card

noncomputable def minWeight {n : ℕ} (T : Tri n) : Finset (Diag n)→ℤ := BooleanDiff.diff (fun S=>(minimum T S:ℤ))

noncomputable def nextCount {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : ℤ := residual T S (S.card+1)

noncomputable def nextWeight {n : ℕ} (T : Tri n) : Finset (Diag n)→ℤ := BooleanDiff.diff (nextCount T)

noncomputable def mixed {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : ℤ :=
  ∑P∈S.powersetCard 2,minWeight T P*minWeight T (S\P)

noncomputable def quintic {n : ℕ} (T : Tri n) (S : Finset (Diag n)) : ℤ := minWeight T S-mixed T S

theorem next_mul {n : ℕ} (hn : 2≤n) (T : Tri n) {A B : Finset (Diag n)}
    (dis : Disjoint A B) (ind : profile T (A∪B)=profile T A*profile T B) :
    nextCount T (A∪B)=nextCount T A*minimum T B+(minimum T A:ℤ)*nextCount T B := by
  classical
  let k:=A.card+B.card+1
  have eq:=congrArg (PowerSeries.coeff k) ind
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    AssocCuts.profile,PowerSeries.coeff_mk] at eq
  let val (i : ℕ) := residual T A i*residual T B (k-i)
  have sub : {A.card,A.card+1}⊆range (k+1) := by
    intro i hi;simp only [mem_insert,mem_singleton] at hi
    apply mem_range.mpr;dsimp [k];omega
  have shorten : (∑i∈{A.card,A.card+1},val i)=∑i∈range (k+1),val i := by
    apply sum_subset sub
    intro i h ne
    have up:=mem_range.mp h
    simp only [mem_insert,mem_singleton,not_or] at ne
    by_cases lt : i<A.card
    · simp only [val,residual_le_rank hn T A _ lt,zero_mul]
    · have short : k-i<B.card := by dsimp [k] at *;omega
      simp only [val,residual_le_rank hn T B _ short,mul_zero]
  rw [←shorten] at eq
  rw [sum_insert (notMem_singleton.mpr (show A.card≠A.card+1 by omega)),sum_singleton] at eq
  simp only [val,show k-A.card=B.card+1 by dsimp [k];omega,show k-(A.card+1)=B.card by dsimp [k];omega] at eq
  unfold nextCount minimum
  rw [card_union_of_disjoint dis,show A.card+B.card+1=k from rfl,eq]
  push_cast
  ring

theorem minWeight_product {n : ℕ} (hn : 2≤n) {T : Tri n} {L R : Finset (Diag n)} (ind : Independent T L R) :
    minWeight T (L∪R)=minWeight T L*minWeight T R := by
  apply BooleanDiff.product ind.dis
  intro A a B b
  exact_mod_cast ind.min_mul hn a b

theorem nextWeight_product {n : ℕ} (hn : 2≤n) {T : Tri n} {L R : Finset (Diag n)} (ind : Independent T L R) :
    nextWeight T (L∪R)=nextWeight T L*minWeight T R+minWeight T L*nextWeight T R := by
  apply BooleanDiff.product_pair ind.dis
  intro A a B b
  exact next_mul hn T (ind.dis.mono a b) (ind.profile_mul A a B b)

theorem minWeight_empty {n : ℕ} (T : Tri n) : minWeight T ∅=1 := by
  simp only [minWeight,BooleanDiff.empty,min_empty,Nat.cast_one]

theorem nextWeight_empty {n : ℕ} (T : Tri n) : nextWeight T ∅=0 := by
  have h:=congrArg (PowerSeries.coeff 1) (profile_empty T)
  simp only [AssocCuts.profile,PowerSeries.coeff_mk,PowerSeries.coeff_one,if_neg (by decide : (1:ℕ)≠0)] at h
  simp [nextWeight,nextCount,h]

theorem minWeight_one {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (size : S.card=1) :
    minWeight T S=0 := by
  obtain ⟨a,rfl⟩:=card_eq_one.mp size
  rw [minWeight,←insert_empty_eq a,BooleanDiff.insert_diff _ ∅ a (notMem_empty _),BooleanDiff.empty,BooleanDiff.empty]
  simp [min_empty,min_single hn (sub (mem_singleton_self _))]

theorem rank_transform {α : Type*} [DecidableEq α] (q : Finset α→ℤ) (X : Finset α) (r : ℕ) :
    (∑S∈X.powersetCard r,q S)=
      ∑t∈range (r+1),((X.card-t).choose (r-t):ℤ)*∑A∈X.powersetCard t,BooleanDiff.diff q A := by
  calc
    _ = ∑S∈X.powersetCard r,∑t∈range (r+1),∑A∈S.powersetCard t,BooleanDiff.diff q A := by
      apply sum_congr rfl
      intro S hs
      rw [←BooleanDiff.inversion q S,Finset.sum_powerset,(mem_powersetCard.mp hs).2]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      have h:=sum_subset_weights X r t (by have:=mem_range.mp ht;omega) (BooleanDiff.diff q)
      simpa only [nsmul_eq_mul] using h

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.minWeight_product
#print axioms PolygonShell.Fifth.rank_transform
