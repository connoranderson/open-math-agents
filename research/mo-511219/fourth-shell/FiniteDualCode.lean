import Mathlib

/-! Finite binary tree codes. Every present node is a vertex, and the two
child positions are sorted by subtree size and the derived structural order. -/
open Finset
namespace AssocTreeCode

inductive Code where
  | empty
  | node (left right : Code)
  deriving DecidableEq, Repr, Ord, Inhabited

namespace Code

def nodes : Code → ℕ
  | empty => 0
  | node l r => l.nodes + r.nodes + 1

def keep (l r : Code) : Bool :=
  l.nodes < r.nodes || (l.nodes == r.nodes && compare l r != .gt)

def join (l r : Code) : Code := if keep l r then node l r else node r l

theorem nodes_join (l r : Code) : (join l r).nodes = l.nodes + r.nodes + 1 := by
  unfold join
  split <;> simp [nodes,Nat.add_comm]

abbrev Address := List Bool

def push (b : Bool) : Address ↪ Address := ⟨List.cons b,fun _ _ h => (List.cons.inj h).2⟩

@[simp] theorem push_apply (b : Bool) (p : Address) : push b p = b :: p := rfl

def vertices : Code → Finset Address
  | empty => ∅
  | node l r => insert [] (l.vertices.map (push false) ∪ r.vertices.map (push true))

@[simp] theorem nil_vertices (l r : Code) : [] ∈ (node l r).vertices := mem_insert_self _ _

@[simp] theorem left_vertices (l r : Code) (p : Address) :
    (false :: p) ∈ (node l r).vertices ↔ p ∈ l.vertices := by simp [vertices]

@[simp] theorem right_vertices (l r : Code) (p : Address) :
    (true :: p) ∈ (node l r).vertices ↔ p ∈ r.vertices := by simp [vertices]

theorem vertices_card (c : Code) : c.vertices.card=c.nodes := by
  induction c with
  | empty => rfl
  | node l r lh rh =>
    have dis : Disjoint (l.vertices.map (push false)) (r.vertices.map (push true)) := by
      apply disjoint_left.mpr
      rintro _ x y
      obtain ⟨p,_,rfl⟩ := mem_map.mp x
      obtain ⟨q,_,eq⟩ := mem_map.mp y
      exact Bool.noConfusion (List.cons.inj eq).1
    rw [vertices,card_insert_of_notMem (by simp),card_union_of_disjoint dis,card_map,card_map,lh,rh]
    rfl

def child (p q : Address) : Prop := q=p++[false] ∨ q=p++[true]

instance (p q : Address) : Decidable (child p q) := by unfold child; infer_instance

theorem child_length {p q : Address} (h : child p q) : q.length=p.length+1 := by
  rcases h with rfl|rfl <;> simp

abbrev Vertex (c : Code) := ↥c.vertices

def graph (c : Code) : SimpleGraph c.Vertex where
  Adj p q := child p.val q.val ∨ child q.val p.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun p h => by rcases h with h|h <;> have a:=child_length h <;> omega⟩

instance (c : Code) : DecidableRel c.graph.Adj := fun p q => inferInstanceAs (Decidable (child p.val q.val ∨ child q.val p.val))

end Code

def codes : (n : ℕ) → Finset Code
  | 0 => {.empty}
  | n+1 => (range (n+1)).biUnion (fun i => if _h : i≤n then
      (codes i).biUnion (fun l => (codes (n-i)).image (Code.join l)) else ∅)
termination_by n => n

theorem zero_mem_codes : Code.empty ∈ codes 0 := by rw [codes]; simp

theorem join_mem_codes {l r : Code} (hl : l ∈ codes l.nodes) (hr : r ∈ codes r.nodes) :
    Code.join l r ∈ codes (Code.join l r).nodes := by
  rw [Code.nodes_join,codes]
  apply mem_biUnion.mpr
  refine ⟨l.nodes,mem_range.mpr (by omega),?_⟩
  simp only [dif_pos (show l.nodes ≤ l.nodes + r.nodes by omega),
    show l.nodes+r.nodes-l.nodes=r.nodes by omega]
  exact mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ hr⟩

end AssocTreeCode
#print axioms AssocTreeCode.join_mem_codes
