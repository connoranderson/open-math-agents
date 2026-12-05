import FiniteDualCode

open Finset
namespace AssocTreeCode

inductive Decor (V : Type*) where
  | empty
  | node (vertex : V) (left right : Decor V)

namespace Decor
variable {V : Type*}

def shape : Decor V → Code
  | empty => .empty
  | node _ l r => .node l.shape r.shape

def root : Decor V → Option V
  | empty => none
  | node v _ _ => some v

def branch (v : V) (l r : Decor V) : Decor V :=
  if Code.keep l.shape r.shape then node v l r else node v r l

theorem shape_branch (v : V) (l r : Decor V) : (branch v l r).shape=Code.join l.shape r.shape := by
  unfold branch Code.join
  split <;> rfl

theorem root_branch (v : V) (l r : Decor V) : (branch v l r).root=some v := by
  unfold branch
  split <;> rfl

def lookup : Decor V → Code.Address → Option V
  | empty, _ => none
  | node v _ _, [] => some v
  | node _ l _, false :: p => l.lookup p
  | node _ _ r, true :: p => r.lookup p

@[simp] theorem lookup_nil (t : Decor V) : t.lookup []=t.root := by cases t <;> rfl

theorem lookup_exists (t : Decor V) (p : Code.Address) :
    (∃v,t.lookup p=some v) ↔ p∈t.shape.vertices := by
  induction t generalizing p with
  | empty => simp [lookup,shape,Code.vertices]
  | node v l r lh rh =>
    cases p with
    | nil => simp [lookup,shape]
    | cons b p => cases b <;> simp [lookup,shape,lh,rh]


def Well (children : V→Finset V) : Decor V → Prop
  | empty => True
  | node v l r => Well children l ∧ Well children r ∧
      (∀w,w∈children v ↔ l.root=some w ∨ r.root=some w) ∧
      (∀w,l.root=some w → r.root≠some w)

theorem well_branch (children : V→Finset V) (v : V) (l r : Decor V)
    (wl : l.Well children) (wr : r.Well children) (cover : ∀w,w∈children v ↔ l.root=some w ∨ r.root=some w)
    (distinct : ∀w,l.root=some w → r.root≠some w) :
    (branch v l r).Well children := by
  unfold branch
  split
  · exact ⟨wl,wr,cover,distinct⟩
  · exact ⟨wr,wl,fun w=>(cover w).trans or_comm,fun w a b=>distinct w b a⟩

theorem lookup_children {children : V→Finset V} {t : Decor V} (wt : t.Well children)
    {p : Code.Address} {v : V} (lp : t.lookup p=some v) :
    (∀w,w∈children v ↔ t.lookup (p++[false])=some w ∨ t.lookup (p++[true])=some w) ∧
    (∀w,t.lookup (p++[false])=some w → t.lookup (p++[true])≠some w) := by
  induction t generalizing p with
  | empty => contradiction
  | node z l r lh rh =>
    cases p with
    | nil =>
      change some z=some v at lp
      obtain rfl := Option.some.inj lp
      simpa only [List.nil_append,lookup,lookup_nil] using wt.2.2
    | cons b p =>
      cases b with
      | false => exact lh wt.1 lp
      | true => exact rh wt.2.1 lp

theorem lookup_parent (t : Decor V) {p : Code.Address} {b : Bool} {w : V}
    (child : t.lookup (p++[b])=some w) : ∃v,t.lookup p=some v := by
  induction t generalizing p with
  | empty => contradiction
  | node v l r lh rh =>
    cases p with
    | nil => exact ⟨v,rfl⟩
    | cons h p => cases h with
      | false => exact lh child
      | true => exact rh child

theorem build [DecidableEq V] {children : V→Finset V} (cap : ∀v,(children v).card≤2)
    (rank : V→ℕ) (down : ∀v,∀w∈children v,rank w<rank v) (v : V) :
    ∃t : Decor V,t.root=some v ∧ t.Well children ∧ t.shape∈codes t.shape.nodes := by
  induction h : rank v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    have recur (w) (hw : w∈children v) := ih (rank w) (h ▸ down v w hw) w rfl
    have combine (l r : Decor V) (wl : l.Well children) (wr : r.Well children)
        (cl : l.shape∈codes l.shape.nodes) (cr : r.shape∈codes r.shape.nodes)
        (cover : ∀w,w∈children v ↔ l.root=some w ∨ r.root=some w)
        (dist : ∀w,l.root=some w → r.root≠some w) :
        ∃t : Decor V,t.root=some v ∧ t.Well children ∧ t.shape∈codes t.shape.nodes := by
      refine ⟨branch v l r,root_branch ..,well_branch children v l r wl wr cover dist,?_⟩
      rw [shape_branch]
      exact join_mem_codes cl cr
    rcases (show (children v).card=0 ∨ (children v).card=1 ∨ (children v).card=2 by have:=cap v;omega) with zero|one|two
    · have eq:=card_eq_zero.mp zero
      exact combine empty empty trivial trivial zero_mem_codes zero_mem_codes (by simp [eq,root]) (by simp [root])
    · obtain ⟨a,eq⟩:=card_eq_one.mp one
      obtain ⟨l,lr,wl,cl⟩:=recur a (eq ▸ mem_singleton_self _)
      exact combine l empty wl trivial cl zero_mem_codes (by intro w; rw [eq,lr]; change w∈({a}:Finset V) ↔ some a=some w ∨ none=some w; simp [eq_comm]) (by simp [root])
    · obtain ⟨a,b,ne,eq⟩:=card_eq_two.mp two
      obtain ⟨l,lr,wl,cl⟩:=recur a (eq ▸ mem_insert_self ..)
      obtain ⟨r,rr,wr,cr⟩:=recur b (by rw [eq];simp)
      exact combine l r wl wr cl cr (by simp [eq,lr,rr,eq_comm]) (by simp [lr,rr,Ne.symm ne])

end Decor
end AssocTreeCode

#print axioms AssocTreeCode.Decor.build
