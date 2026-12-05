import FaceSupport

open Classical Finset OMA.S_mo_511219
namespace AssocCuts.Frame
variable {n a b : ℕ} (E : Frame n a b)

theorem split_support (A : Tri a) (B : Tri b) (S : Finset (Diag n)) (sub : S⊆E.joined A B)
    (clear : Disjoint S E.walls) :
    ∃L⊆A.val,∃R⊆B.val, E.lifted L R=S ∧ L.card+R.card=S.card := by
  classical
  let L:=A.val.filter (fun x=>lift E.left x∈S)
  let R:=B.val.filter (fun x=>lift E.right x∈S)
  have l : L⊆A.val := filter_subset .. 
  have r : R⊆B.val := filter_subset ..
  have eq : E.lifted L R=S := by
    ext d
    constructor
    · intro h
      rcases mem_union.mp h with h|h <;> obtain ⟨p,hp,rfl⟩:=mem_map.mp h <;> exact (mem_filter.mp hp).2
    · intro h
      rcases (E.mem_joined ..).mp (sub h) with wall|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
      · exact False.elim (disjoint_left.mp clear h wall)
      · exact mem_union_left _ (mem_map_of_mem _ (mem_filter.mpr ⟨hx,h⟩))
      · exact mem_union_right _ (mem_map_of_mem _ (mem_filter.mpr ⟨hx,h⟩))
  have dis : Disjoint (L.map (lift E.left)) (R.map (lift E.right)) := by
    apply disjoint_left.mpr
    intro x hL hR
    obtain ⟨p,hp,rfl⟩:=mem_map.mp hL
    obtain ⟨q,hq,eqp⟩:=mem_map.mp hR
    exact E.disjoint p (A.prop.1 p (l hp)) q (B.prop.1 q (r hq)) eqp.symm
  refine ⟨L,l,R,r,eq,?_⟩
  rw [←eq,lifted,card_union_of_disjoint dis,card_map,card_map]

end AssocCuts.Frame
#print axioms AssocCuts.Frame.split_support
