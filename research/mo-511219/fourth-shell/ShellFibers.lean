import PairFibers
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

private instance (n : ℕ) : Finite (Tri n) := by unfold Tri;infer_instance

theorem shell_decomposed {n : ℕ} (hn : 2≤n) (T : Tri n) (k : ℕ) (small : k≤3) :
    s n T k=∑ A∈T.val.powersetCard k,
      Set.ncard {V : Tri n | ((assoc n).Reachable T V ∧ (assoc n).dist T V=k) ∧ T.val \ V.val=A} := by
  classical
  let := Fintype.ofFinite (Tri n)
  let Y := (univ : Finset (Tri n)).filter (fun V=>(assoc n).Reachable T V ∧ (assoc n).dist T V=k)
  have setY : {V : Tri n | (assoc n).Reachable T V ∧ (assoc n).dist T V=k}=(Y : Set (Tri n)) := by
    ext;simp [Y]
  have fits (U) (hU : U∈Y) : T.val \ U.val∈T.val.powersetCard k := by
    obtain ⟨reach,dist⟩:=(mem_filter.mp hU).2
    exact mem_powersetCard.mpr ⟨sdiff_subset,(deleted_eq_of_dist_le_three hn reach (by omega)).trans dist⟩
  rw [s,setY,Set.ncard_coe_finset,card_eq_sum_card_fiberwise (f:=fun U : Tri n=>T.val \ U.val) fits]
  apply sum_congr rfl
  intro A _
  have setA : {V : Tri n | ((assoc n).Reachable T V ∧ (assoc n).dist T V=k) ∧ T.val \ V.val=A} =
      ((Y.filter (fun V=>T.val \ V.val=A)) : Set (Tri n)) := by ext;simp [Y]
  rw [setA,Set.ncard_coe_finset]

theorem pair_conflict_iff {n : ℕ} {T : Tri n} {a b : Diag n} (ha : a∈T.val) (hb : b∈T.val)
    (ab : a≠b) : {a,b}∈conflictPairs T ↔ Crosses (replacement T a) (replacement T b) := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,hit⟩:=(mem_filter.mp h).2
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with e|e <;> subst y
    · simp [Crosses] at hit
    · exact hit
    · exact hit.symm
    · simp [Crosses] at hit
  · intro hit
    apply mem_filter.mpr
    exact ⟨mem_powersetCard.mpr ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb),card_pair ab⟩,a,by simp,b,by simp,hit⟩

theorem two_shell_exact {n : ℕ} (hn : 2≤n) (T : Tri n) :
    s n T 2 = T.val.card.choose 2+(conflictPairs T).card := by
  classical
  rw [shell_decomposed hn T 2 (by decide)]
  let E:=T.val.powersetCard 2
  calc
    _ = ∑A∈E,(1 + if A∈conflictPairs T then 1 else 0) := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨sub,card⟩:=mem_powersetCard.mp hA
      obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp card
      have ha:=sub (mem_insert_self a _)
      have hb:=sub (mem_insert_of_mem (mem_singleton_self b))
      have eq : {V : Tri n | ((assoc n).Reachable T V ∧ (assoc n).dist T V=2) ∧ T.val \ V.val={a,b}} =
          {V : Tri n | T.val \ V.val={a,b}} := by
        ext V
        simp only [Set.mem_ofPred_eq]
        constructor
        · exact And.right
        · intro del
          have two : (T.val \ V.val).card=2:=by rw [del,card_pair ab]
          obtain ⟨W,w,v⟩:=two_deleted_path hn two
          let path : (assoc n).Walk T V:=.cons w (.cons v .nil)
          have near : (assoc n).dist T V≤2 := (assoc n).dist_le path
          have reach : (assoc n).Reachable T V:=⟨path⟩
          exact ⟨⟨reach,by have low:=deleted_le_dist hn reach;omega⟩,del⟩
      rw [eq,pair_fiber hn ha hb ab]
      simp only [pair_conflict_iff ha hb ab]
      split <;> rfl
    _ = _ := by
      rw [sum_add_distrib,Finset.sum_boole]
      have filt : E.filter (·∈conflictPairs T)=conflictPairs T := by
        ext A;simp only [mem_filter]
        exact ⟨And.right,fun h=>⟨(mem_filter.mp h).1,h⟩⟩
      rw [filt]
      simp [E]

#print axioms shell_decomposed
#print axioms two_shell_exact
end AssocFar
