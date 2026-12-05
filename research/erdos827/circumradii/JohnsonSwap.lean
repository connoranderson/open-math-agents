import JohnsonSlide

/-! Transposition of adjacent labels on triples in the nine-vertex Johnson graph. -/
namespace JohnsonNine
open Finset
abbrev Vertex := Finset (Fin 9)
def swapV (i : Fin 8) (T : Vertex) : Vertex := T.map (Equiv.swap i.castSucc i.succ).toEmbedding
def mass (T : Vertex) : ℕ := ∑ x ∈ T, x.val

@[simp] theorem mem_swapV {i : Fin 8} {T : Vertex} {x : Fin 9} :
    x ∈ swapV i T ↔ Equiv.swap i.castSucc i.succ x ∈ T := by
  change x ∈ T.map _ ↔ _
  rw [Equiv.toEmbedding, mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    change Equiv.swap i.castSucc i.succ y = x at he
    simpa only [← he,Equiv.swap_apply_self] using hy
  · intro h
    exact ⟨_,h,Equiv.swap_apply_self ..⟩

@[simp] theorem swapV_swapV (i : Fin 8) (T : Vertex) : swapV i (swapV i T)=T := by ext; simp
@[simp] theorem card_swapV (i : Fin 8) (T : Vertex) : (swapV i T).card=T.card := card_map _
theorem swapV_mono (i : Fin 8) {T U : Vertex} (h : T ⊆ U) : swapV i T ⊆ swapV i U := map_subset_map.mpr h

theorem neq_labels (i : Fin 8) : i.castSucc ≠ i.succ := by
  intro he
  have h := congrArg Fin.val he
  simp at h

theorem fixed_swap (i : Fin 8) {T : Vertex} (h : i.castSucc ∈ T ↔ i.succ ∈ T) :
    swapV i T = T := by
  ext x
  rw [mem_swapV]
  by_cases l : x=i.castSucc
  · subst x; simpa using h.symm
  by_cases r : x=i.succ
  · subst x; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne l r]

theorem shift_eq (i : Fin 8) {T : Vertex} (hi : i.succ∈T) (lo : i.castSucc∉T) :
    swapV i T = insert i.castSucc (T.erase i.succ) := by
  ext x
  rw [mem_swapV]
  by_cases l : x=i.castSucc
  · subst x; simp [hi]
  by_cases r : x=i.succ
  · subst x; simp [lo,(neq_labels i).symm]
  simp [Equiv.swap_apply_of_ne_of_ne l r,l,r]

theorem mass_lower (i : Fin 8) {T : Vertex} (hi : i.succ∈T) (lo : i.castSucc∉T) :
    mass (swapV i T) < mass T := by
  rw [shift_eq i hi lo]
  unfold mass
  rw [sum_insert (fun h => lo (mem_of_mem_erase h))]
  calc
    _ < i.succ.val + ∑ x ∈ T.erase i.succ, x.val :=
      Nat.add_lt_add_right (Nat.lt_succ_self i.val) _
    _ = _ := (Nat.add_comm ..).trans (sum_erase_add T (fun x : Fin 9 => x.val) hi)

theorem low_of_mass (i : Fin 8) {T : Vertex} (h : mass T < mass (swapV i T)) :
    i.castSucc∈T ∧ i.succ∉T := by
  by_cases l : i.castSucc∈T <;> by_cases r : i.succ∈T
  · rw [fixed_swap i (iff_of_true l r)] at h; omega
  · exact ⟨l,r⟩
  · have g := mass_lower i r l; omega
  · rw [fixed_swap i (iff_of_false l r)] at h; omega

/-- Adjacent triples with opposite transposition directions are each other's mates. -/
theorem adjacent_mates (i : Fin 8) {T U : Vertex} (t3 : T.card=3) (u3 : U.card=3)
    (share : (T∩U).card=2) (tr : i.succ∈T) (tl : i.castSucc∉T)
    (ul : i.castSucc∈U) (ur : i.succ∉U) : swapV i T = U := by
  have interT : T∩U = T.erase i.succ := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => mem_erase.mpr ⟨fun eq => ur (eq ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
    · rw [card_erase_of_mem tr, t3, share]
  have interU : T∩U = U.erase i.castSucc := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => mem_erase.mpr ⟨fun eq => tl (eq ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    · rw [card_erase_of_mem ul, u3, share]
  rw [shift_eq i tr tl,← interT,interU,insert_erase ul]

theorem fixed_of_mass (i : Fin 8) {T : Vertex} (eq : mass T = mass (swapV i T)) :
    swapV i T = T := by
  by_cases l : i.castSucc∈T <;> by_cases r : i.succ∈T
  · exact fixed_swap i (iff_of_true l r)
  · have hl : i.succ∈swapV i T := by simpa using l
    have hr : i.castSucc∉swapV i T := by simpa using r
    have g := mass_lower i hl hr
    rw [swapV_swapV] at g; omega
  · have g := mass_lower i r l; omega
  · exact fixed_swap i (iff_of_false l r)

end JohnsonNine
