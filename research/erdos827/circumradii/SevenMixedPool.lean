import SevenMixedScore

/-! Marked square labels retain their original sign class after each deletion. -/
open Finset
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]

def cell (S : Finset α) (c : α → Fin 4) (i : Fin 4) : Finset α := S.filter (c · = i)

def SafeCounts (p n : ℕ) : Prop := p=0 ∨ n=0 ∨ p≤2 ∧ n≤2

def Cover (G : Finset (Finset α)) (S : Finset α) (c : α → Fin 4) : Prop :=
  ∀ A ⊆ S, (A.card=8 ∨ A.card=7 ∧ SafeCounts (cell A c 2).card (cell A c 3).card) →
    ∃ Y ∈ G, Y⊆A

def Floor (α : Type*) [DecidableEq α] (q : Fin 4 → ℕ) (b : ℕ) : Prop :=
  ∀ (G : Finset (Finset α)) (S : Finset α) (c : α → Fin 4), (∀T∈G,T.card=5) →
    Cover G S c → (∀i,(cell S c i).card=q i) → b ≤ score G S (cell S c 0)

def dec (q : Fin 4 → ℕ) (j i : Fin 4) := q i - if j=i then 1 else 0

def demote (q : Fin 4 → ℕ) (i : Fin 4) := if i=0 then q i-1 else if i=1 then q i+1 else q i

theorem cell_erase (S : Finset α) (c : α → Fin 4) (x : α) (i : Fin 4) :
    cell (S.erase x) c i = (cell S c i).erase x := by ext; simp [cell,and_assoc]

omit [DecidableEq α] in
theorem cover_subset {G : Finset (Finset α)} {S S' : Finset α} {c : α → Fin 4}
    (h : Cover G S c) (sub : S'⊆S) : Cover G S' c := fun A A' => h A (A'.trans sub)

theorem erase_card (S : Finset α) (c : α → Fin 4) {x : α} (hx : x∈S) (i : Fin 4) :
    (cell (S.erase x) c i).card=dec (fun j => (cell S c j).card) (c x) i := by
  rw [cell_erase]
  by_cases eq : c x=i
  · simpa only [dec,if_pos eq] using (card_erase_of_mem (s:=cell S c i) (a:=x) (mem_filter.mpr ⟨hx,eq⟩))
  · simp [dec,eq,erase_eq_of_notMem (show x∉cell S c i from fun h => eq (mem_filter.mp h).2)]

theorem cell_update_ne {S : Finset α} {c : α → Fin 4} {x : α} (hx : c x=0)
    (i : Fin 4) (n0 : i≠0) (n1 : i≠1) : cell S (Function.update c x 1) i=cell S c i := by
  ext y
  by_cases eq : y=x
  · subst y; simp [cell,hx,Ne.symm n0,Ne.symm n1]
  · simp [cell,Function.update_of_ne eq]

theorem cell_update_zero {S : Finset α} {c : α → Fin 4} {x : α} (_hx : c x=0) :
    cell S (Function.update c x 1) 0 = (cell S c 0).erase x := by
  ext y
  by_cases eq : y=x
  · subst y; simp [cell]
  · simp [cell,eq]

theorem cell_update_one {S : Finset α} {c : α → Fin 4} {x : α} (mem : x∈S) (_hx : c x=0) :
    cell S (Function.update c x 1) 1 = insert x (cell S c 1) := by
  ext y
  by_cases eq : y=x
  · subst y; simp [cell,mem]
  · simp [cell,eq]

theorem update_card (S : Finset α) (c : α → Fin 4) {x : α} (mem : x∈S) (hx : c x=0)
    (i : Fin 4) : (cell S (Function.update c x 1) i).card=demote (fun j => (cell S c j).card) i := by
  by_cases q0 : i=0
  · subst i
    exact (congrArg Finset.card (cell_update_zero (S:=S) hx)).trans
      (card_erase_of_mem (s:=cell S c 0) (mem_filter.mpr ⟨mem,hx⟩))
  by_cases q1 : i=1
  · subst i
    exact (congrArg Finset.card (cell_update_one (S:=S) mem hx)).trans
      (card_insert_of_notMem (s:=cell S c 1) (by simp [cell,hx]))
  simpa only [demote,if_neg q0,if_neg q1] using congrArg Finset.card (cell_update_ne (S:=S) hx i q0 q1)

theorem cover_update {G : Finset (Finset α)} {S : Finset α} {c : α → Fin 4}
    (h : Cover G S c) {x : α} (hx : c x=0) : Cover G S (Function.update c x 1) := by
  intro A sub hA
  rw [cell_update_ne hx 2 (by decide) (by decide),cell_update_ne hx 3 (by decide) (by decide)] at hA
  exact h _ sub hA

omit [DecidableEq α] in
theorem sum_cells (S : Finset α) (c : α → Fin 4) (v : Fin 4 → ℕ) :
    (∑i:Fin 4,(cell S c i).card * v i) = ∑ x∈S,v (c x) := by
  simpa [cell] using Finset.sum_fiberwise' S c v

omit [DecidableEq α] in
theorem sum_cell_cards (S : Finset α) (c : α → Fin 4) : (∑i:Fin 4,(cell S c i).card)=S.card := by
  simpa using sum_cells S c (fun _ => 1)

theorem score_erase_self (G : Finset (Finset α)) (S D : Finset α) (x : α) :
    score G (S.erase x) (D.erase x) = score G (S.erase x) D := by
  unfold score
  apply sum_congr rfl
  intro Y _
  by_cases sub : Y⊆S.erase x
  · have nx : x∉Y := fun hy => (mem_erase.mp (sub hy)).1 rfl
    simp [sub,inter_erase,nx]
  · simp [sub]

theorem floor_zero (q : Fin 4 → ℕ) : Floor α q 0 := by intro; intros; omega

theorem floor_base (q : Fin 4 → ℕ)
    (h : (∑i,q i)=8 ∨ (∑i,q i)=7 ∧ SafeCounts (q 2) (q 3)) :
    Floor α q (2^(5-(q 1+q 2+q 3))) := by
  intro G S c five cov cards
  have eq := sum_cell_cards S c
  simp_rw [cards] at eq
  obtain ⟨Y,hY,ys⟩ := cov S (Subset.refl _) (by simpa [cards,←eq] using h)
  have sub : Y\cell S c 0 ⊆ S\cell S c 0 := fun z hz => mem_sdiff.mpr ⟨ys (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have bound := card_le_card sub
  have hd : cell S c 0 ⊆ S := filter_subset _ _
  rw [card_sdiff_of_subset (s:=cell S c 0) (t:=S) hd,cards] at bound
  have split := card_sdiff_add_card_inter Y (cell S c 0)
  rw [five _ hY] at split
  rw [Fin.sum_univ_four] at eq
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans (score_simple G S _ Y hY ys)

end SharpHyperbola.Mixed
