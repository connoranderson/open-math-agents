import OrderedFlips
import TwoDeleted
import ConflictPairs
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

theorem retains_first {n : ℕ} {T : Tri n} {a b : Diag n} (ha : a∈T.val) (hb : b∈T.val) :
    replacement T a∈(move (move T a) b).val := by
  have m : replacement T a∈(move T a).val := move_val T ha ▸ mem_insert_self ..
  exact move_keep m (fun eq=>repl_notMem T ha (eq ▸ hb))

theorem move_two_deletions {n : ℕ} {T : Tri n} {a b : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (ab : a≠b) :
    T.val \ (move (move T a) b).val={a,b} := by
  classical
  let V:=move (move T a) b
  have ga:=retains_first ha hb
  have aout : a∉V.val := fun av=>V.prop.2.1 _ ga _ av ((exclusive T a ha a ha).mpr rfl)
  have ba:=move_keep hb ab.symm
  have bout : b∉V.val := by
    dsimp only [V]
    rw [move_val _ ba]
    simp only [mem_insert,mem_erase,ne_self_iff_false,false_and,or_false]
    exact fun eq=>repl_notMem _ ba (eq ▸ ba)
  ext e
  simp only [mem_insert,mem_singleton,mem_sdiff]
  constructor
  · rintro ⟨t,nu⟩
    by_contra! miss
    exact nu (move_keep (move_keep t miss.1) miss.2)
  · rintro (rfl|rfl)
    · exact ⟨ha,aout⟩
    · exact ⟨hb,bout⟩

theorem pair_outcomes {n : ℕ} (hn : 2≤n) {T U : Tri n} {a b : Diag n} (ab : a≠b)
    (del : T.val \ U.val={a,b}) : U=move (move T a) b ∨ U=move (move T b) a := by
  have h2 : (T.val \ U.val).card=2 := by rw [del,card_pair ab]
  obtain ⟨V,one,two⟩:=two_deleted_path hn h2
  obtain ⟨x,_,rfl⟩:=adj_move hn one
  obtain ⟨y,_,rfl⟩:=adj_move hn two
  have miss (e) (he : e∈({a,b} : Finset _)) : e=x ∨ e=y := by
    have t:=mem_sdiff.mp (del.symm ▸ he)
    by_contra! ne
    exact t.2 (move_keep (move_keep t.1 ne.1) ne.2)
  have ma:=miss a (by simp)
  have mb:=miss b (by simp)
  grind

theorem pair_fiber {n : ℕ} (hn : 2≤n) {T : Tri n} {a b : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (ab : a≠b) :
    Set.ncard {U : Tri n | T.val \ U.val={a,b}} =
      if Crosses (replacement T a) (replacement T b) then 2 else 1 := by
  classical
  have ss : {U : Tri n | T.val \ U.val={a,b}} =
      ({move (move T a) b,move (move T b) a} : Set _) := by
    ext U
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    refine ⟨pair_outcomes hn ab,?_⟩
    rintro (rfl|rfl)
    · exact move_two_deletions ha hb ab
    · exact (move_two_deletions hb ha ab.symm).trans (Finset.pair_comm _ _)
  rw [ss]
  by_cases meet : Crosses (replacement T a) (replacement T b)
  · have ne : move (move T a) b≠move (move T b) a := by
      intro eq
      have ma := retains_first ha hb
      rw [eq] at ma
      exact (move (move T b) a).prop.2.1 _ ma _ (retains_first hb ha) meet
    rw [if_pos meet,Set.ncard_pair ne]
  · rw [if_neg meet,move_comm ha hb ab meet]
    simp

#print axioms pair_fiber
end AssocFar
