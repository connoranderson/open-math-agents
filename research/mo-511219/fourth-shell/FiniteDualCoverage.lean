import FiniteDualOrientation
import DualTree
import DualLinked

open Finset SimpleGraph
namespace AssocTreeCode
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem predecessor_unique (tree : G.IsTree) {r v : V} {k : ℕ} (dist : G.dist r v=k+1) :
    ∃! w, G.Adj v w ∧ G.dist r w=k := by
  obtain ⟨q,hq,len⟩:=tree.connected.exists_path_of_dist v r
  have hlen : q.length=k+1 := len.trans ((G.dist_comm ..).trans dist)
  cases q with
  | nil => simp at hlen
  | @cons a b _ ab p =>
    have pl : p.length=k := by simpa using hlen
    have pb : G.dist b r≤k := pl ▸ G.dist_le p
    have ba := tree.dist_eq_dist_add_one_of_adj r ab
    have good : G.dist r b=k := by rw [G.dist_comm (u:=b) (v:=r)] at pb; omega
    refine ⟨b,⟨ab,good⟩,?_⟩
    intro c hc
    obtain ⟨t,ht,tl⟩:=tree.connected.exists_path_of_dist c r
    have len' : (t.cons hc.1).length = G.dist v r := by simpa [tl, hc.2,G.dist_comm (u:=c) (v:=r)] using hlen.symm.trans len
    have eq := (tree.existsUnique_path v r).unique ((t.cons hc.1).isPath_of_length_eq_dist len') hq
    simpa only [Walk.snd_cons] using congrArg Walk.snd eq

noncomputable def root_orientation (tree : G.IsTree) (cap : ∀v,G.degree v≤3) (r : V) (small : G.degree r≤2) :
    Orientation G := by
  let children (v : V) := (G.neighborFinset v).filter (fun w => G.dist r w=G.dist r v+1)
  have mem {u v : V} : v∈children u ↔ G.Adj u v ∧ G.dist r v=G.dist r u+1 := by simp [children]
  have prev (v : V) (ne : v≠r) := predecessor_unique G tree (k:=G.dist r v-1) (r:=r) (v:=v)
    (by have:= (tree.connected r v).pos_dist_of_ne ne.symm;omega)
  refine ⟨r,G.dist r,children,G.dist_self,fun _ h => ((tree.connected _ _).dist_eq_zero_iff.mp h).symm,
    fun _ _ h => (mem.mp h).2,?_,?_,?_,?_⟩
  · intro w wr
    obtain ⟨u,⟨wu,d⟩,_⟩:=prev w wr
    exact ⟨u,mem.mpr ⟨wu.symm,by have:= (tree.connected r w).pos_dist_of_ne wr.symm;omega⟩⟩
  · intro u v w uw vw
    obtain ⟨a,da⟩:=mem.mp uw
    obtain ⟨b,db⟩:=mem.mp vw
    have unique := predecessor_unique G tree da
    exact unique.unique ⟨a.symm,rfl⟩ ⟨b.symm,by omega⟩
  · intro v
    by_cases eq : v=r
    · subst v
      exact (card_le_card (filter_subset ..)).trans ((G.card_neighborFinset_eq_degree r).le.trans small)
    obtain ⟨u,⟨vu,d⟩,_⟩:=prev v eq
    have sub : children v ⊆ (G.neighborFinset v).erase u := by
      intro w hw
      obtain ⟨adj,h⟩:=mem.mp hw
      exact mem_erase.mpr ⟨fun e => by subst w;omega,(G.mem_neighborFinset ..).mpr adj⟩
    have le := card_le_card sub
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr vu),card_neighborFinset_eq_degree] at le
    have :=cap v;omega
  · intro v w
    simp only [mem]
    constructor
    · intro a
      rcases tree.dist_eq_dist_add_one_of_adj r a with h|h
      · exact Or.inr ⟨a.symm,h⟩
      · exact Or.inl ⟨a,h⟩
    · rintro (⟨a,_⟩|⟨a,_⟩)
      · exact a
      · exact a.symm

theorem subcubic_coverage (tree : G.IsTree) (cap : ∀v,G.degree v≤3) :
    ∃c∈codes (Fintype.card V), Nonempty (G ≃g c.graph) := by
  classical
  have small : ∃v,G.degree v≤2 := by
    cases subsingleton_or_nontrivial V with
    | inl ss =>
      obtain ⟨r⟩:=tree.connected.nonempty
      have h:=G.degree_lt_card_verts r
      have c:=Fintype.card_le_one_iff_subsingleton.mpr ss
      exact ⟨r,by omega⟩
    | inr nt =>
      obtain ⟨v,h⟩:=tree.exists_vert_degree_one_of_nontrivial
      exact ⟨v,by omega⟩
  obtain ⟨r,h⟩ := small
  exact (root_orientation G tree cap r h).covered

theorem triangulation_coverage {n : ℕ} (hn : 3≤n) (T : OMA.S_mo_511219.Tri n) :
    ∃c∈codes (n-2),Nonempty (AssocDual.graph T ≃g c.graph) := by
  classical
  rw [←AssocDual.face_count hn T]
  exact subcubic_coverage _ (AssocDual.isTree hn T) (AssocDual.subcubic T)

end AssocTreeCode
#print axioms AssocTreeCode.subcubic_coverage
#print axioms AssocTreeCode.triangulation_coverage
