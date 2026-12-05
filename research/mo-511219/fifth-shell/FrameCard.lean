import PolygonFrame
import Geom

open OMA.S_mo_511219 EarDistance
namespace AssocCuts.Frame

theorem filter_card {n a b : ℕ} (E : AssocCuts.Frame n a b) (A : Tri a) (B : Tri b)
    (p : Diag n → Prop) [DecidablePred p] :
    ((E.joined A B).filter p).card =
      (E.walls.filter p).card+(A.val.filter (p ∘ lift E.left)).card + (B.val.filter (p ∘ lift E.right)).card := by
  classical
  have wl : Disjoint E.walls (A.val.map (lift E.left)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hs;obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hs
    exact E.left_no_wall _ (A.prop.1 _ hx) hd
  have wr : Disjoint E.walls (B.val.map (lift E.right)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hs;obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hs
    exact E.right_no_wall _ (B.prop.1 _ hx) hd
  have lr : Disjoint (A.val.map (lift E.left)) (B.val.map (lift E.right)) := by
    apply Finset.disjoint_left.mpr
    intro d ha hb;obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨y,hy,e⟩:=Finset.mem_map.mp hb
    exact E.disjoint x (A.prop.1 _ hx) y (B.prop.1 _ hy) e.symm
  have add (s t : Finset (Diag n)) (d : Disjoint s t) :
      ((s∪t).filter p).card=(s.filter p).card+(t.filter p).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint]
    exact d.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  rw [joined,add _ _ (Finset.disjoint_union_left.mpr ⟨wr,lr⟩),add _ _ wl]
  rw [Finset.filter_map,Finset.filter_map,Finset.card_map, Finset.card_map]

theorem raw_eq {n a b : ℕ} (E : AssocCuts.Frame n a b) (A : Tri a) (B : Tri b) :
    raw (E.equiv (A,B)).1 =
    (E.walls.filter (fun d => d.1.val ≠ 0)).card+
    (A.val.filter (fun d => (E.left d.1).val ≠ 0)).card+
    (B.val.filter (fun d => (E.right d.1).val ≠ 0)).card := by
  exact E.filter_card A B (fun d => d.1.val ≠ 0)

end AssocCuts.Frame
