import TreePathFibers

open Finset SimpleGraph

namespace AssocThird.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def pairSet : Sym2 V ↪ Finset V where
  toFun := Sym2.toFinset
  inj' := fun _ _ h => Sym2.ext (fun x => by
    simpa only [Sym2.mem_toFinset] using Finset.ext_iff.mp h x)

omit [Fintype V] in
private theorem pairSet_apply (e : Sym2 V) : pairSet e = e.toFinset := rfl

def rawEdge : G.edgeSet ↪ Finset V := (Function.Embedding.subtype _).trans pairSet

def family (S : Finset G.edgeSet) : Finset (Finset V) := S.map (rawEdge G)

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem rawEdge_apply (e : G.edgeSet) : rawEdge G e = e.val.toFinset := rfl

private theorem support_family {a b : V} (w : G.Walk a b) :
    family G (edgeSupport G w) = w.edges.toFinset.map pairSet := by
  change (edgeSupport G w).map ((Function.Embedding.subtype _).trans pairSet) = _
  rw [← Finset.map_map, raw_edgeSupport]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem adjacent_of_mem {a b : V} {S : Finset G.edgeSet} (h : {a,b} ∈ family G S) :
    G.Adj a b := by
  obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
  have eq : e.val = s(a,b) := pairSet.injective (by
    simpa only [rawEdge_apply, pairSet_apply, Sym2.toFinset_mk_eq] using he)
  exact G.mem_edgeSet.mp (eq ▸ e.property)

theorem realizes_three_vertices (S : Finset G.edgeSet) :
    realizes G S 3 ↔ ∃ a b c d : V, [a,b,c,d].Nodup ∧ family G S = {{a,b},{b,c},{c,d}} := by
  constructor
  · rintro ⟨a, z, w, hp, len, rfl⟩
    cases w with
    | nil => simp at len
    | @cons _ b _ h0 w =>
      cases w with
      | nil => simp at len
      | @cons _ c _ h1 w =>
        cases w with
        | nil => simp at len
        | @cons _ d _ h2 w =>
          cases w with
          | nil =>
            refine ⟨a, b, c, z, hp.support_nodup, ?_⟩
            simp [support_family, pairSet_apply, Sym2.toFinset_mk_eq]
          | cons h w => simp at len
  · rintro ⟨a, b, c, d, nodup, eq⟩
    have h0 : G.Adj a b := adjacent_of_mem G (by rw [eq]; simp)
    have h1 : G.Adj b c := adjacent_of_mem G (by rw [eq]; simp)
    have h2 : G.Adj c d := adjacent_of_mem G (by rw [eq]; simp)
    let w : G.Walk a d := Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.nil)))
    refine ⟨a, d, w, w.isPath_def.mpr nodup, rfl, ?_⟩
    apply Finset.map_injective (rawEdge G)
    change family G (edgeSupport G w) = family G S
    rw [eq, support_family]
    simp [w, pairSet_apply, Sym2.toFinset_mk_eq]

theorem realizes_four_vertices (S : Finset G.edgeSet) :
    realizes G S 4 ↔ ∃ a b c d e : V, [a,b,c,d,e].Nodup ∧ family G S = {{a,b},{b,c},{c,d},{d,e}} := by
  constructor
  · rintro ⟨a, z, w, hp, len, rfl⟩
    cases w with
    | nil => simp at len
    | @cons _ b _ h0 w =>
      cases w with
      | nil => simp at len
      | @cons _ c _ h1 w =>
        cases w with
        | nil => simp at len
        | @cons _ d _ h2 w =>
          cases w with
          | nil => simp at len
          | @cons _ e _ h3 w =>
            cases w with
            | nil =>
              refine ⟨a, b, c, d, z, hp.support_nodup, ?_⟩
              simp [support_family, pairSet_apply, Sym2.toFinset_mk_eq]
            | cons h w => simp at len
  · rintro ⟨a, b, c, d, e, nodup, eq⟩
    have h0 : G.Adj a b := adjacent_of_mem G (by rw [eq]; simp)
    have h1 : G.Adj b c := adjacent_of_mem G (by rw [eq]; simp)
    have h2 : G.Adj c d := adjacent_of_mem G (by rw [eq]; simp)
    have h3 : G.Adj d e := adjacent_of_mem G (by rw [eq]; simp)
    let w : G.Walk a e := Walk.cons h0 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.nil))))
    refine ⟨a, e, w, w.isPath_def.mpr nodup, rfl, ?_⟩
    apply Finset.map_injective (rawEdge G)
    change family G (edgeSupport G w) = family G S
    rw [eq, support_family]
    simp [w, pairSet_apply, Sym2.toFinset_mk_eq]

end AssocThird.Tree

#print axioms AssocThird.Tree.realizes_three_vertices
#print axioms AssocThird.Tree.realizes_four_vertices

