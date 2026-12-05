import FourthBranchCenters
import TreePathFibers

open Classical Finset SimpleGraph AssocThird.Tree
namespace AssocDual

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def pathSupport (S : Finset G.edgeSet) : Prop :=
  ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ edgeSupport G w = S

theorem path_singleton (e : G.edgeSet) : pathSupport G {e} := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    have adj := G.mem_edgeSet.mp he
    refine ⟨x,y,Walk.cons adj Walk.nil,?_,?_⟩
    · simp [Walk.isPath_def,adj.ne]
    · ext f
      simp [Subtype.ext_iff]

theorem path_attach {u v : V} {w : G.Walk u v} (tree : G.IsTree) (hp : w.IsPath)
    (f : G.edgeSet) (touch : u ∈ f.val) (fresh : f ∉ edgeSupport G w) :
    pathSupport G (insert f (edgeSupport G w)) := by
  let x := Sym2.Mem.other touch
  have fe : s(x,u) = f.val := (Sym2.eq_swap).trans (Sym2.other_spec touch)
  have adj : G.Adj x u := G.mem_edgeSet.mp (fe ▸ f.prop)
  refine ⟨x,v,w.cons adj,(tree.isAcyclic.isPath_iff_isTrail _).mpr (hp.isTrail.cons adj ?_),?_⟩
  · simpa only [fe, ←mem_edgeSupport] using fresh
  · ext e
    simp only [mem_edgeSupport,Walk.edges_cons,List.mem_cons,mem_insert,fe,Subtype.ext_iff]

theorem path_vertex_even {u v : V} {w : G.Walk u v} (hp : w.IsPath) (x : V) (xu : x≠u) (xv : x≠v) :
    Even (((edgeSupport G w) ∩ incident G x).card) := by
  classical
  let lift : G.edgeSet ↪ Sym2 V := Function.Embedding.subtype _
  have eq : ((edgeSupport G w) ∩ incident G x).map lift = w.edges.toFinset.filter (fun e => x∈e) := by
    ext e
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_edgeSupport ..).mp (mem_inter.mp hf).1),
        (mem_incident ..).mp (mem_inter.mp hf).2⟩
    · intro h
      obtain ⟨raw,touch⟩ := mem_filter.mp h
      have m := List.mem_toFinset.mp raw
      let f : G.edgeSet := ⟨e,w.edges_subset_edgeSet m⟩
      exact mem_map.mpr ⟨f,mem_inter.mpr ⟨(mem_edgeSupport ..).mpr m,(mem_incident ..).mpr touch⟩,rfl⟩
  rw [←card_map (f:=lift),eq,hp.isTrail.edges_nodup.card_eq_countP]
  exact (hp.isTrail.even_countP_edges_iff x).mpr (fun _ => ⟨xu,xv⟩)

theorem grow_path {S P : Finset G.edgeSet} (tree : G.IsTree) (path : pathSupport G P)
    (low : ∀x, (S ∩ incident G x).card ≤ 2) (sub : P ⊆ S) (f : G.edgeSet) (fs : f∈S) (fp : f∉P)
    (touch : ∃ e ∈ P, G.lineGraph.Adj e f) : pathSupport G (insert f P) := by
  classical
  obtain ⟨u,v,w,hp,rfl⟩ := path
  obtain ⟨e,he,contact⟩ := touch
  obtain ⟨_,x,xe,xf⟩ := lineGraph_adj_iff_exists.mp contact
  by_cases xu : x=u
  · exact path_attach G tree hp f (xu ▸ xf) fp
  by_cases xv : x=v
  · have rev : edgeSupport G w.reverse = edgeSupport G w := by ext d; simp
    rw [←rev]
    exact path_attach G tree hp.reverse f (xv ▸ xf) (rev ▸ fp)
  let A := edgeSupport G w ∩ incident G x
  have ne : A.Nonempty := ⟨e,mem_inter.mpr ⟨he,(mem_incident ..).mpr xe⟩⟩
  have par := path_vertex_even G hp x xu xv
  change Even A.card at par
  have pos := card_pos.mpr ne
  have fresh : f ∉ A := fun h => fp (mem_inter.mp h).1
  have inc : insert f A ⊆ S ∩ incident G x :=
    insert_subset (mem_inter.mpr ⟨fs,(mem_incident ..).mpr xf⟩) (fun g hg => mem_inter.mpr ⟨sub (mem_inter.mp hg).1,(mem_inter.mp hg).2⟩)
  have too := (card_le_card inc).trans (low x)
  rw [card_insert_of_notMem fresh] at too
  obtain ⟨k,hk⟩ := par
  omega

theorem pathSupport_of_linked {S : Finset G.edgeSet} (tree : G.IsTree) (link : edgeLinked G S)
    (low : ∀x, (S ∩ incident G x).card ≤ 2) : pathSupport G S := by
  classical
  have complete (P : Finset G.edgeSet) (sub : P ⊆ S) (ne : P.Nonempty) (path : pathSupport G P) :
      pathSupport G S := by
    generalize hrest : (S \ P).card = k
    induction k using Nat.strong_induction_on generalizing P with
    | h k ih =>
      by_cases eq : P=S
      · exact eq ▸ path
      have nr : (S \ P).Nonempty := sdiff_nonempty.mpr (fun back => eq (Subset.antisymm sub back))
      obtain ⟨e,ep,f,fr,ef⟩ := link.2 P (S\P) (union_sdiff_of_subset sub) (Finset.disjoint_left.mpr (fun _ h m => (mem_sdiff.mp m).2 h)) ne nr
      obtain ⟨fs,fp⟩ := mem_sdiff.mp fr
      have step := grow_path G tree path low sub f fs fp ⟨e,ep,ef⟩
      have small : (S \ insert f P).card < k := by
        rw [←hrest,card_sdiff_of_subset (insert_subset fs sub),card_sdiff_of_subset sub,card_insert_of_notMem fp]
        have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
        omega
      exact ih _ small (insert f P) (insert_subset fs sub) (insert_nonempty ..) step rfl
  obtain ⟨e,he⟩ := link.1
  exact complete {e} (singleton_subset_iff.mpr he) (singleton_nonempty _) (path_singleton G e)

end AssocDual

#print axioms AssocDual.pathSupport_of_linked
