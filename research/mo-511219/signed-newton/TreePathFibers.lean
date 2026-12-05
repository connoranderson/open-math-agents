import TreeBudgets
import Mathlib.Combinatorics.SimpleGraph.Trails

open Classical Finset SimpleGraph
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def edgeSupport {u v : V} (w : G.Walk u v) : Finset G.edgeSet :=
  univ.filter (fun e=>e.val∈w.edges)

@[simp] theorem mem_edgeSupport {u v : V} (w : G.Walk u v) (e : G.edgeSet) :
    e∈edgeSupport G w ↔ e.val∈w.edges := by simp [edgeSupport]

theorem raw_edgeSupport {u v : V} (w : G.Walk u v) :
    (edgeSupport G w).map (Function.Embedding.subtype _)=w.edges.toFinset := by
  ext e
  simp only [mem_map,List.mem_toFinset,mem_edgeSupport]
  exact ⟨fun ⟨a,h,eq⟩=>eq ▸ h,fun h=>⟨⟨e,w.edges_subset_edgeSet h⟩,h,rfl⟩⟩

theorem support_card {u v : V} {w : G.Walk u v} (hp : w.IsPath) :
    (edgeSupport G w).card=w.length := by
  rw [←card_map (s:=edgeSupport G w) (Function.Embedding.subtype _),raw_edgeSupport,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges]

private theorem end_set {u v x y : V} {p : G.Walk u v} {q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (uv : u≠v) (xy : x≠y)
    (same : edgeSupport G p=edgeSupport G q) : ({u,v}:Finset V)={x,y} := by
  have eq : p.edges.toFinset=q.edges.toFinset := by rw [←raw_edgeSupport,←raw_edgeSupport,same]
  have perm : p.edges.Perm q.edges := List.perm_ext_iff_of_nodup hp.isTrail.edges_nodup hq.isTrail.edges_nodup |>.mpr
    (fun a => by simpa only [List.mem_toFinset] using (eq ▸ Iff.rfl : a∈p.edges.toFinset ↔ a∈q.edges.toFinset))
  ext a
  have count:=perm.countP_eq (p:=fun e=> decide (a∈e))
  have e : (a≠u ∧ a≠v) ↔ (a≠x ∧ a≠y) := by
    have e₁:=hp.isTrail.even_countP_edges_iff a
    have e₂:=hq.isTrail.even_countP_edges_iff a
    exact ⟨fun a=>e₂.mp (count ▸ e₁.mpr (fun _=>a)) xy,
      fun a=>e₁.mp (count.symm ▸ e₂.mpr (fun _=>a)) uv⟩
  simp only [mem_insert,mem_singleton]
  tauto

noncomputable def geodesic (tree : G.IsTree) (p : V×V) : G.Walk p.1 p.2 :=
  (tree.connected.exists_path_of_dist p.1 p.2).choose

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem geodesic_spec (tree : G.IsTree) (p : V×V) :
    (geodesic G tree p).IsPath ∧ (geodesic G tree p).length=G.dist p.1 p.2 :=
  (tree.connected.exists_path_of_dist p.1 p.2).choose_spec

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem geodesic_unique (tree : G.IsTree) {u v : V} {w : G.Walk u v} (h : w.IsPath) :
    geodesic G tree (u,v)=w := (tree.existsUnique_path u v).unique (geodesic_spec G tree (u,v)).1 h

def realizes (S : Finset G.edgeSet) (k : ℕ) :=
  ∃u v : V,∃w : G.Walk u v,w.IsPath ∧ w.length=k ∧ edgeSupport G w=S

theorem ordered_supports (tree : G.IsTree) (k : ℕ) (pos : 0<k) (Fam : Finset (Finset G.edgeSet))
    (shape : ∀S,S∈Fam ↔ realizes G S k) : totalLayer G k=2*Fam.card := by
  classical
  let E (p : V×V) := edgeSupport G (geodesic G tree p)
  have fits (p) (ph : p∈orderedLayer G k) : E p∈Fam := by
    have dist:=(mem_filter.mp ph).2
    exact (shape _).mpr ⟨p.1,p.2,_,(geodesic_spec G tree p).1,(geodesic_spec G tree p).2.trans dist,rfl⟩
  rw [←orderedLayer_card,card_eq_sum_card_fiberwise (f:=E) fits]
  have each (S) (hs : S∈Fam) : ((orderedLayer G k).filter (fun p=>E p=S)).card=2 := by
    obtain ⟨u,v,w,hp,len,rfl⟩:=(shape S).mp hs
    have gw:=geodesic_unique G tree hp
    have rev:=geodesic_unique G tree hp.reverse
    have dst:=(geodesic_spec G tree (u,v)).2.symm
    change G.dist u v=(geodesic G tree (u,v)).length at dst
    rw [gw,len] at dst
    have uv : u≠v:=by rintro rfl;rw [G.dist_self] at dst;omega
    have reversed : edgeSupport G w.reverse=edgeSupport G w := by ext e;simp
    have eq : ((orderedLayer G k).filter (fun p=>E p=edgeSupport G w))={(u,v),(v,u)} := by
      ext ⟨x,y⟩
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨dist,same⟩
        have hd : G.dist x y=k:=(mem_filter.mp dist).2
        have xy : x≠y:=by rintro rfl;rw [G.dist_self] at hd;omega
        have z:=end_set G (geodesic_spec G tree (x,y)).1 hp xy uv same
        have a : x∈({u,v}:Finset V):=z ▸ mem_insert_self ..
        have b : y∈({u,v}:Finset V):=z ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert,mem_singleton] at a b
        rcases a with rfl|rfl <;> rcases b with h|h <;> subst y <;> simp_all
      · rintro (eq|eq)
        · cases eq
          exact ⟨mem_filter.mpr ⟨mem_univ _,dst⟩,congrArg (edgeSupport G) gw⟩
        · cases eq
          exact ⟨mem_filter.mpr ⟨mem_univ _,(G.dist_comm ..).trans dst⟩,(congrArg (edgeSupport G) rev).trans reversed⟩
    rw [eq,card_pair (by intro eq;exact uv (congrArg Prod.fst eq))]
  calc
    _ = ∑_S∈Fam,2 := sum_congr rfl each
    _ = _ := by simp [Nat.mul_comm]

end AssocThird.Tree
#print axioms AssocThird.Tree.ordered_supports
