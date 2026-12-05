import DissectionGraph

open Classical Finset OMA.S_mo_511219
namespace AssocCuts.Frame
variable {n a b : ℕ} (E : Frame n a b)

def lifted (S : Finset (Diag a)) (R : Finset (Diag b)) :=
  S.map (lift E.left) ∪ R.map (lift E.right)

theorem not_wall_lifted {A : Tri a} {B : Tri b} {S : Finset (Diag a)} {R : Finset (Diag b)}
    (hs : S⊆A.val) (hr : R⊆B.val) {w : Diag n} (hw : w∈E.walls) : w∉E.lifted S R := by
  intro h
  rcases mem_union.mp h with h|h <;> obtain ⟨x,hx,rfl⟩:=mem_map.mp h
  · exact E.left_no_wall x (A.prop.1 x (hs hx)) hw
  · exact E.right_no_wall x (B.prop.1 x (hr hx)) hw

private theorem lift_mem_left {A : Tri a} {B : Tri b} {S : Finset (Diag a)} {R : Finset (Diag b)}
    (hr : R⊆B.val) {x : Diag a} (hx : x∈A.val) : lift E.left x∈E.lifted S R ↔ x∈S := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨z,hz,eq⟩:=mem_map.mp h
    · exact (lift E.left).injective eq ▸ hz
    · exact False.elim (E.disjoint _ (A.prop.1 x hx) _ (B.prop.1 z (hr hz)) eq.symm)
  · exact fun h=>mem_union_left _ (mem_map_of_mem _ h)

private theorem lift_mem_right {A : Tri a} {B : Tri b} {S : Finset (Diag a)} {R : Finset (Diag b)}
    (hs : S⊆A.val) {x : Diag b} (hx : x∈B.val) : lift E.right x∈E.lifted S R ↔ x∈R := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨z,hz,eq⟩:=mem_map.mp h
    · exact False.elim (E.disjoint _ (A.prop.1 z (hs hz)) _ (B.prop.1 x hx) eq)
    · exact (lift E.right).injective eq ▸ hz
  · exact fun h=>mem_union_right _ (mem_map_of_mem _ h)

theorem lost_set (A A' : Tri a) (B B' : Tri b) :
    E.joined A B \ E.joined A' B'=E.lifted (A.val\A'.val) (B.val\B'.val) := by
  ext d
  constructor
  · intro h
    obtain ⟨old,absent⟩:=mem_sdiff.mp h
    rcases (E.mem_joined ..).mp old with wall|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact False.elim (absent ((E.mem_joined ..).mpr (.inl wall)))
    · exact mem_union_left _ (mem_map_of_mem _ (mem_sdiff.mpr ⟨hx,fun h=>absent ((E.in_left (A.prop.1 x hx) ..).mpr h)⟩))
    · exact mem_union_right _ (mem_map_of_mem _ (mem_sdiff.mpr ⟨hx,fun h=>absent ((E.in_right (B.prop.1 x hx) ..).mpr h)⟩))
  · intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨x,hx,rfl⟩:=mem_map.mp h <;> obtain ⟨old,absent⟩:=mem_sdiff.mp hx
    · exact mem_sdiff.mpr ⟨(E.in_left (A.prop.1 x old) ..).mpr old,fun h=>absent ((E.in_left (A.prop.1 x old) ..).mp h)⟩
    · exact mem_sdiff.mpr ⟨(E.in_right (B.prop.1 x old) ..).mpr old,fun h=>absent ((E.in_right (B.prop.1 x old) ..).mp h)⟩

theorem lost_iff (A A' : Tri a) (B B' : Tri b) {S : Finset (Diag a)} {R : Finset (Diag b)}
    (hs : S⊆A.val) (hr : R⊆B.val) :
    E.joined A B \ E.joined A' B'=E.lifted S R ↔ A.val\A'.val=S ∧ B.val\B'.val=R := by
  rw [E.lost_set]
  constructor
  · intro eq
    constructor
    · ext x
      by_cases hx : x∈A.val
      · rw [←E.lift_mem_left (S:=A.val\A'.val) (B:=B) (R:=B.val\B'.val) sdiff_subset hx,eq,E.lift_mem_left hr hx]
      · exact ⟨fun h=>(hx (mem_sdiff.mp h).1).elim,fun h=>(hx (hs h)).elim⟩
    · ext x
      by_cases hx : x∈B.val
      · rw [←E.lift_mem_right (R:=B.val\B'.val) (A:=A) (S:=A.val\A'.val) sdiff_subset hx,eq,E.lift_mem_right hs hx]
      · exact ⟨fun h=>(hx (mem_sdiff.mp h).1).elim,fun h=>(hx (hr h)).elim⟩
  · rintro ⟨p,q⟩;rw [p,q]

theorem keeps_walls {A : Tri a} {B : Tri b} {S : Finset (Diag a)} {R : Finset (Diag b)}
    (hs : S⊆A.val) (hr : R⊆B.val) (V : Tri n) (h : E.joined A B\V.val=E.lifted S R) :
    E.walls⊆V.val := by
  intro w hw
  by_contra missing
  exact E.not_wall_lifted hs hr hw (h ▸ mem_sdiff.mpr ⟨(E.mem_joined ..).mpr (.inl hw),missing⟩)

end AssocCuts.Frame
#print axioms AssocCuts.Frame.lost_iff
#print axioms AssocCuts.Frame.keeps_walls
