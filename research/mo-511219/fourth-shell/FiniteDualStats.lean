import FiniteDualCode
import Mathlib.Combinatorics.SimpleGraph.Metric

open Finset SimpleGraph
namespace AssocTreeCode.Code

/-- Distance in a rooted tree encoded by binary addresses. -/
def gap : Address → Address → ℕ
  | [],q => q.length
  | p,[] => p.length
  | a::p,b::q => if a=b then gap p q else p.length+q.length+2

def valence (c : Code) (p : Address) : ℕ :=
  (c.vertices.filter (fun q => child p q ∨ child q p)).card

def branches (c : Code) : ℕ := (c.vertices.filter (fun p => c.valence p=3)).card

def layerPairs (c : Code) (k : ℕ) : ℕ :=
  ((c.vertices ×ˢ c.vertices).filter (fun z => gap z.1 z.2=k)).card

structure Parameters where
  d : ℕ
  b : ℕ
  W : ℕ
  F : ℕ
  P : ℕ
  deriving DecidableEq, Repr

def parameters (c : Code) : Parameters :=
  ⟨c.nodes-1,c.branches,c.layerPairs 3/2,c.layerPairs 4/2,c.layerPairs 5/2⟩

theorem gap_self (p : Address) : gap p p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa [gap] using ih

theorem gap_parts (p q : Address) : ∃u v w : Address,p=u++v ∧ q=u++w ∧ gap p q=v.length+w.length := by
  induction p generalizing q with
  | nil => exact ⟨[],[],q,rfl,rfl,by simp [gap]⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨[],a::p,[],rfl,rfl,by simp [gap]⟩
    | cons b q =>
      by_cases eq : a=b
      · subst b
        obtain ⟨u,v,w,l,r,d⟩:=ih q
        exact ⟨a::u,v,w,by simp [l],by simp [r],by simp [gap,d]⟩
      · exact ⟨[],a::p,b::q,rfl,rfl,by simp [gap,eq];omega⟩

theorem gap_step (p q : Address) (b : Bool) :
    gap (p++[b]) q ≤ gap p q+1 ∧ gap p q≤gap (p++[b]) q+1 := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => decide +revert
    | cons a q => by_cases e:b=a <;> (simp [gap,e]; try omega)
  | cons a p ih =>
    cases q with
    | nil => simp [gap]
    | cons v q => by_cases e:a=v <;> (simp [gap,e,ih q]; try omega)

theorem prefix_mem {c : Code} {p : Address} {b : Bool} (h : p++[b]∈c.vertices) : p∈c.vertices := by
  induction c generalizing p with
  | empty => simp [vertices] at h
  | node l r lh rh =>
    cases p with
    | nil => exact nil_vertices ..
    | cons x p =>
      cases x with
      | false => exact (left_vertices ..).mpr (lh ((left_vertices ..).mp h))
      | true => exact (right_vertices ..).mpr (rh ((right_vertices ..).mp h))

theorem prefix_walk (c : Code) (u v : Address) (h : u++v ∈ c.vertices) :
    ∃hu : u∈c.vertices,∃w : c.graph.Walk ⟨u,hu⟩ ⟨u++v,h⟩, w.length=v.length := by
  induction v using List.reverseRecOn with
  | nil =>
    have hu : u∈c.vertices := by simpa using h
    have eq : (⟨u,hu⟩ : c.Vertex) = ⟨u++[],h⟩ := Subtype.ext (List.append_nil u).symm
    exact ⟨hu,Walk.nil.copy rfl eq,by simp⟩
  | append_singleton v b ih =>
    have ev := List.append_assoc u v [b]
    have prev := prefix_mem (ev.symm ▸ h)
    obtain ⟨hu,w,wl⟩:=ih prev
    have adj : c.graph.Adj ⟨u++v,prev⟩ ⟨u++(v++[b]),h⟩ := by
      apply Or.inl
      cases b with
      | false => exact Or.inl ev.symm
      | true => exact Or.inr ev.symm
    exact ⟨hu,w.concat adj,by simp [wl]⟩

theorem gap_le_walk {c : Code} {p q : c.Vertex} (w : c.graph.Walk p q) : gap p.val q.val≤w.length := by
  induction w with
  | nil => simp [gap_self]
  | @cons a b z ab path ih =>
    have step : gap a.val z.val ≤ gap b.val z.val+1 := by
      rcases ab with (h|h)|(h|h)
      · rw [h];exact (gap_step _ _ false).2
      · rw [h];exact (gap_step _ _ true).2
      · rw [h];exact (gap_step _ _ false).1
      · rw [h];exact (gap_step _ _ true).1
    rw [Walk.length_cons];omega

theorem gap_dist (c : Code) (p q : c.Vertex) : gap p.val q.val=c.graph.dist p q := by
  obtain ⟨u,v,w,lv,lw,d⟩:=gap_parts p.val q.val
  have pm : u++v∈c.vertices := lv ▸ p.prop
  have qm : u++w∈c.vertices := lw ▸ q.prop
  obtain ⟨hu,a,al⟩:=prefix_walk c u v pm
  obtain ⟨_,b,bl⟩:=prefix_walk c u w qm
  have pEq : (⟨u++v,pm⟩:c.Vertex)=p := Subtype.ext lv.symm
  have qEq : (⟨u++w,qm⟩:c.Vertex)=q := Subtype.ext lw.symm
  let path : c.graph.Walk p q := pEq ▸ qEq ▸ a.reverse.append b
  have len : path.length = gap p.val q.val := by
    subst pEq;subst qEq
    simp [path,d,al,bl]
  have reach : c.graph.Reachable p q := ⟨path⟩
  obtain ⟨minw,mw⟩:=reach.exists_walk_length_eq_dist
  exact Nat.le_antisymm (mw ▸ gap_le_walk minw) (len ▸ c.graph.dist_le path)

end AssocTreeCode.Code
#print axioms AssocTreeCode.Code.gap_dist
