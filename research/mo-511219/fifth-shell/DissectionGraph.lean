import FrameCard
import Mathlib.Combinatorics.SimpleGraph.Prod

open Classical Finset OMA.S_mo_511219
open scoped ENat
namespace AssocCuts.Frame
variable {n a b : ℕ} (E : Frame n a b)

theorem in_left {x : Diag a} (hx : IsDiag a x) (A : Tri a) (B : Tri b) :
    lift E.left x∈E.joined A B ↔ x∈A.val := by
  rw [E.mem_joined]
  constructor
  · rintro (hw|⟨p,hp,eq⟩|⟨p,hp,eq⟩)
    · exact False.elim (E.left_no_wall x hx hw)
    · exact (lift E.left).injective eq ▸ hp
    · exact False.elim (E.disjoint x hx p (B.prop.1 p hp) eq.symm)
  · exact fun h=>.inr (.inl ⟨x,h,rfl⟩)

theorem in_right {x : Diag b} (hx : IsDiag b x) (A : Tri a) (B : Tri b) :
    lift E.right x∈E.joined A B ↔ x∈B.val := by
  rw [E.mem_joined]
  constructor
  · rintro (hw|⟨p,hp,eq⟩|⟨p,hp,eq⟩)
    · exact False.elim (E.right_no_wall x hx hw)
    · exact False.elim (E.disjoint p (A.prop.1 p hp) x hx eq)
    · exact (lift E.right).injective eq ▸ hp
  · exact fun h=>.inr (.inr ⟨x,h,rfl⟩)

theorem lost_card (A A' : Tri a) (B B' : Tri b) :
    (E.joined A B \ E.joined A' B').card=(A.val\A'.val).card+(B.val\B'.val).card := by
  classical
  rw [sdiff_eq_filter,E.filter_card]
  have w : E.walls.filter (·∉E.joined A' B')=∅ := by
    exact filter_eq_empty_iff.mpr (fun d hd=>not_not_intro ((E.mem_joined ..).mpr (.inl hd)))
  rw [w,card_empty,zero_add]
  congr 1
  · apply congrArg Finset.card
    rw [sdiff_eq_filter]
    exact filter_congr (fun x hx=>not_congr (E.in_left (A.prop.1 x hx) A' B'))
  · apply congrArg Finset.card
    rw [sdiff_eq_filter]
    exact filter_congr (fun x hx=>not_congr (E.in_right (B.prop.1 x hx) A' B'))

private theorem diff_zero {m : ℕ} {U V : Tri m} : (U.val\V.val).card=0 ↔ U=V := by
  constructor
  · intro h
    have sub:=sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    apply Subtype.ext
    apply Subset.antisymm sub
    intro d hd
    by_contra missing
    obtain ⟨e,he,c⟩:=U.prop.2.2 d (V.prop.1 d hd) missing
    exact V.prop.2.1 d hd e (sub he) c
  · rintro rfl;simp

private theorem adj_iff_diff {m : ℕ} {U V : Tri m} :
    (assoc m).Adj U V ↔ (U.val\V.val).card=1 ∨ (V.val\U.val).card=1 := by
  rw [assoc,SimpleGraph.fromRel_adj]
  constructor
  · exact And.right
  · intro hits
    refine ⟨?_,hits⟩
    rintro rfl
    simp at hits

theorem joined_adj (A A' : Tri a) (B B' : Tri b) :
    (assoc n).Adj (E.equiv (A,B)).1 (E.equiv (A',B')).1 ↔
    ((assoc a).boxProd (assoc b)).Adj (A,B) (A',B') := by
  rw [adj_iff_diff,SimpleGraph.boxProd_adj]
  change (_=1 ∨ _=1) ↔ ((assoc a).Adj A A' ∧ B=B') ∨ ((assoc b).Adj B B' ∧ A=A')
  change ((E.joined A B \ E.joined A' B').card=1 ∨ (E.joined A' B' \ E.joined A B).card=1) ↔ _
  rw [E.lost_card,E.lost_card,adj_iff_diff,adj_iff_diff]
  constructor
  · intro h
    rcases h with h|h
    · by_cases az : (A.val\A'.val).card=0
      · exact .inr ⟨.inl (by omega),diff_zero.mp az⟩
      · exact .inl ⟨.inl (by omega),diff_zero.mp (by omega)⟩
    · by_cases az : (A'.val\A.val).card=0
      · exact .inr ⟨.inr (by omega),(diff_zero.mp az).symm⟩
      · exact .inl ⟨.inr (by omega),(diff_zero.mp (by omega : (B'.val\B.val).card=0)).symm⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩) <;> simpa using h

noncomputable def graphIso : (assoc a).boxProd (assoc b) ≃g
    (assoc n).induce {T : Tri n | E.walls ⊆ T.val} :=
  ⟨E.equiv,fun {x y} => E.joined_adj x.1 y.1 x.2 y.2⟩

theorem weak_edist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (step : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y) ∨ f x=f y) (u v : V) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  have path {x y : V} (p : G.Walk x y) : H.edist (f x) (f y) ≤ p.length := by
    induction p with
    | nil => simp
    | @cons x z y xz tail ih =>
      have one:=SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (step xz)
      calc
        _ ≤ H.edist (f x) (f z)+H.edist (f z) (f y) := H.edist_triangle
        _ ≤ 1+(tail.length : ℕ∞) := add_le_add one ih
        _ = _ := by simp [add_comm]
  by_cases reach : G.Reachable u v
  · obtain ⟨p,eq⟩:=reach.exists_walk_length_eq_edist
    rw [←eq]
    exact path p
  · rw [SimpleGraph.edist_eq_top_of_not_reachable reach]
    exact le_top

private theorem iso_edist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v)=G.edist u v := by
  apply le_antisymm (weak_edist e (fun h=>.inl (e.map_rel_iff.mpr h)) ..)
  simpa using (weak_edist e.symm (fun h=>.inl (e.symm.map_rel_iff.mpr h)) (e u) (e v))

theorem induced_edist (A A' : Tri a) (B B' : Tri b) :
    ((assoc n).induce {T : Tri n | E.walls ⊆ T.val}).edist (E.equiv (A,B)) (E.equiv (A',B')) =
      (assoc a).edist A A' + (assoc b).edist B B' := by
  exact (iso_edist E.graphIso (A,B) (A',B')).trans (SimpleGraph.edist_boxProd ..)

theorem ambient_edist_le (A A' : Tri a) (B B' : Tri b) :
    (assoc n).edist (E.equiv (A,B)).1 (E.equiv (A',B')).1 ≤
      (assoc a).edist A A' + (assoc b).edist B B' := by
  rw [←E.induced_edist]
  exact weak_edist (G:=(assoc n).induce {T : Tri n | E.walls⊆T.val})
    Subtype.val (fun h=>.inl h) _ _

end AssocCuts.Frame
#print axioms AssocCuts.Frame.graphIso
#print axioms AssocCuts.Frame.induced_edist
#print axioms AssocCuts.Frame.ambient_edist_le
