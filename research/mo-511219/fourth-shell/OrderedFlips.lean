import CleanMoves
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts
namespace AssocFar

noncomputable def flipAt {n : ℕ} (T : Tri n) (a : Diag n) (ha : a∈T.val) : Tri n :=
  choose (flip_at T ha)

theorem flipAt_val {n : ℕ} (T : Tri n) (a : Diag n) (ha : a∈T.val) :
    (flipAt T a ha).val = insert (replacement T a) (T.val.erase a) := by
  unfold flipAt replacement
  rw [dif_pos ha]
  exact (choose_spec (choose_spec (flip_at T ha)).2).2

noncomputable def move {n : ℕ} (T : Tri n) (a : Diag n) : Tri n :=
  if ha : a∈T.val then flipAt T a ha else T

theorem move_spec {n : ℕ} (T : Tri n) {a : Diag n} (ha : a∈T.val) : Flip a T (move T a) := by
  rw [move,dif_pos ha]
  exact choose_spec (flip_at T ha)

theorem move_val {n : ℕ} (T : Tri n) {a : Diag n} (ha : a∈T.val) :
    (move T a).val = insert (replacement T a) (T.val.erase a) := by
  rw [move,dif_pos ha,flipAt_val]

theorem move_keep {n : ℕ} {T : Tri n} {a b : Diag n} (hb : b∈T.val) (ne : b≠a) :
    b∈(move T a).val := by
  by_cases ha : a∈T.val
  · rw [move_val T ha];exact mem_insert_of_mem (mem_erase.mpr ⟨ne,hb⟩)
  · simpa [move,ha] using hb

theorem adj_move {n : ℕ} (hn : 2≤n) {U V : Tri n} (h : (assoc n).Adj U V) :
    ∃a∈U.val,V=move U a := by
  obtain ⟨a,fa⟩:=flip_of_adj hn h
  exact ⟨a,fa.1,flip_deterministic fa (move_spec U fa.1)⟩

theorem replacement_of_exclusive {n : ℕ} {T : Tri n} {b g : Diag n} (hb : b∈T.val)
    (ex : ∀z∈T.val,Crosses g z ↔ z=b) : replacement T b=g := by
  have gb := (ex b hb).mpr rfl
  obtain ⟨V,_,newV⟩:=exact_swap T hb (valid_of_cross gb) ex
  have eq := flip_deterministic (move_spec T hb) (show Flip b T V from ⟨hb,g,gb.symm,newV⟩)
  have rs : replacement T b∈V.val := eq ▸ (move_val T hb ▸ mem_insert_self .. : replacement T b∈(move T b).val)
  rw [newV] at rs
  exact (mem_insert.mp rs).resolve_right (fun z=>repl_notMem T hb (mem_of_mem_erase z))

theorem replacement_after_independent {n : ℕ} {T : Tri n} {a b : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (ne : a≠b) (clear : ¬Crosses (replacement T a) (replacement T b)) :
    replacement (move T a) b=replacement T b := by
  apply replacement_of_exclusive (move_keep hb ne.symm)
  intro z hz
  rw [move_val T ha] at hz
  rcases mem_insert.mp hz with rfl|old
  · have nb : replacement T a≠b := fun eq=>repl_notMem T ha (eq ▸ hb)
    exact ⟨fun h=>(clear h.symm).elim,fun h=>(nb h).elim⟩
  · exact exclusive T b hb z (mem_of_mem_erase old)

theorem move_comm {n : ℕ} {T : Tri n} {a b : Diag n}
    (ha : a∈T.val) (hb : b∈T.val) (ne : a≠b) (clear : ¬Crosses (replacement T a) (replacement T b)) :
    move (move T a) b=move (move T b) a := by
  have ba : b≠replacement T a := fun e=>repl_notMem T ha (e ▸ hb)
  have ab : a≠replacement T b := fun e=>repl_notMem T hb (e ▸ ha)
  apply Subtype.ext
  rw [move_val _ (move_keep hb ne.symm),move_val _ (move_keep ha ne),
    replacement_after_independent ha hb ne clear,replacement_after_independent hb ha ne.symm (fun h=>clear h.symm),
    move_val T ha,move_val T hb,erase_insert_of_ne ba.symm,erase_insert_of_ne ab.symm]
  ext z
  simp only [mem_insert,mem_erase]
  tauto

noncomputable def move3 {n : ℕ} (T : Tri n) (a b c : Diag n) : Tri n :=
  move (move (move T a) b) c

noncomputable def threeOrders {n : ℕ} (T : Tri n) (a b c : Diag n) : Finset (Tri n) :=
  {move3 T a b c, move3 T a c b, move3 T b a c, move3 T b c a, move3 T c a b, move3 T c b a}

#print axioms move_comm
end AssocFar
