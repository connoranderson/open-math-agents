import FiniteDualDecor
import TreeLayers

open Finset SimpleGraph
namespace AssocTreeCode

/-- A finite tree oriented away from a vertex with at most two successors. -/
structure Orientation {V : Type*} [DecidableEq V] (G : SimpleGraph V) where
  root : V
  depth : V→ℕ
  children : V→Finset V
  depth_root : depth root=0
  at_root : ∀v,depth v=0→v=root
  increasing : ∀v,∀w∈children v,depth w=depth v+1
  predecessor : ∀w,w≠root→∃v,w∈children v
  exclusive : ∀u v w,w∈children u→w∈children v→u=v
  cap : ∀v,(children v).card≤2
  edges : ∀v w,G.Adj v w ↔ w∈children v ∨ v∈children w

namespace Orientation
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (o : Orientation G)

theorem decorated [Fintype V] : ∃t : Decor V,t.root=some o.root ∧ t.Well o.children ∧ t.shape∈codes t.shape.nodes := by
  let bound := ∑v,o.depth v
  apply Decor.build o.cap (fun v=>bound-o.depth v)
  intro v w hw
  have below : o.depth w≤bound := Finset.single_le_sum (fun u _=>Nat.zero_le (o.depth u)) (mem_univ w)
  have :=o.increasing v w hw
  omega

variable {t : Decor V} (rt : t.root=some o.root) (wt : t.Well o.children)

include wt in
theorem incoming {p : Code.Address} {b : Bool} {w : V} (atw : t.lookup (p++[b])=some w) :
    ∃v,t.lookup p=some v ∧ w∈o.children v := by
  obtain ⟨v,lv⟩:=t.lookup_parent atw
  refine ⟨v,lv,((Decor.lookup_children wt lv).1 w).mpr ?_⟩
  cases b with
  | false => exact Or.inl atw
  | true => exact Or.inr atw

include rt wt in
theorem depth_lookup {p : Code.Address} {v : V} (lv : t.lookup p=some v) :
    o.depth v=p.length := by
  induction p using List.reverseRecOn generalizing v with
  | nil =>
    have eq : o.root=v := Option.some.inj (rt.symm.trans ((Decor.lookup_nil t).symm.trans lv))
    exact eq ▸ o.depth_root
  | append_singleton p b ih =>
    obtain ⟨u,lu,child⟩:=o.incoming wt lv
    rw [o.increasing u v child,ih lu,List.length_append]
    rfl

include rt wt in
theorem lookup_unique {p q : Code.Address} {v : V} (pv : t.lookup p=some v) (qv : t.lookup q=some v) :
    p=q := by
  induction p using List.reverseRecOn generalizing q v with
  | nil =>
    have c := (o.depth_lookup rt wt qv).symm.trans (o.depth_lookup rt wt pv)
    exact (List.length_eq_zero_iff.mp c).symm
  | append_singleton p b ih =>
    cases q using List.reverseRecOn with
    | nil =>
      have x := (o.depth_lookup rt wt qv).symm.trans (o.depth_lookup rt wt pv)
      simp at x
    | append_singleton q c _ =>
      obtain ⟨u,pu,uc⟩:=o.incoming wt pv
      obtain ⟨w,qw,wc⟩:=o.incoming wt qv
      obtain rfl := o.exclusive u w v uc wc
      obtain rfl := ih pu qw
      have distinct := (Decor.lookup_children wt pu).2 v
      cases b <;> cases c <;> first | rfl | exact (distinct pv qv).elim | exact (distinct qv pv).elim

include rt wt in
theorem lookup_surj (v : V) : ∃p,t.lookup p=some v := by
  induction h:o.depth v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases root : v=o.root
    · exact ⟨[],by rw [Decor.lookup_nil,rt,root]⟩
    obtain ⟨u,uv⟩:=o.predecessor v root
    have step:=o.increasing u v uv
    obtain ⟨p,pu⟩:=ih (o.depth u) (by omega) u rfl
    rcases ((Decor.lookup_children wt pu).1 v).mp uv with x|x
    · exact ⟨p++[false],x⟩
    · exact ⟨p++[true],x⟩

include rt wt in
theorem graph_equiv : Nonempty (G ≃g t.shape.graph) := by
  classical
  let vertex (p : t.shape.Vertex) : V := ((t.lookup_exists p.val).mpr p.prop).choose
  have label (p : t.shape.Vertex) : t.lookup p.val=some (vertex p) :=
    ((t.lookup_exists p.val).mpr p.prop).choose_spec
  have inj : Function.Injective vertex := by
    intro p q eq
    exact Subtype.ext (o.lookup_unique rt wt (label p) ((label q).trans (congrArg some eq.symm)))
  have sur : Function.Surjective vertex := by
    intro v
    obtain ⟨p,pv⟩:=o.lookup_surj rt wt v
    let q : t.shape.Vertex := ⟨p,(t.lookup_exists p).mp ⟨v,pv⟩⟩
    exact ⟨q, Option.some.inj ((label q).symm.trans pv)⟩
  have adj (p q : t.shape.Vertex) : Code.child p.val q.val ↔ vertex q ∈ o.children (vertex p) := by
    have spec := (Decor.lookup_children wt (label p)).1 (vertex q)
    constructor
    · intro pc
      apply spec.mpr
      rcases pc with h|h
      · exact Or.inl (h ▸ label q)
      · exact Or.inr (h ▸ label q)
    · intro h
      rcases spec.mp h with e|e
      · exact Or.inl (o.lookup_unique rt wt (label q) e)
      · exact Or.inr (o.lookup_unique rt wt (label q) e)
  let e : t.shape.graph ≃g G := {
    toEquiv := Equiv.ofBijective vertex ⟨inj,sur⟩
    map_rel_iff' := by
      intro p q
      change G.Adj (vertex p) (vertex q) ↔ Code.child p.val q.val ∨ Code.child q.val p.val
      rw [o.edges,adj,adj] }
  exact ⟨e.symm⟩

include o in
theorem covered [Fintype V] : ∃c∈codes (Fintype.card V),Nonempty (G ≃g c.graph) := by
  obtain ⟨t,rt,wt,code⟩:=o.decorated
  obtain ⟨e⟩:=o.graph_equiv rt wt
  have size := Fintype.card_congr e.toEquiv
  change _ = Fintype.card ↥t.shape.vertices at size
  rw [Fintype.card_coe,Code.vertices_card] at size
  exact ⟨t.shape,size ▸ code,⟨e⟩⟩

end Orientation
end AssocTreeCode

#print axioms AssocTreeCode.Orientation.covered
