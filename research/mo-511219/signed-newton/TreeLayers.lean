import SubcubicPaths

/-! Tree distance layers. Every vertex of a positive layer has a unique
neighbour in the preceding layer; all its other neighbours lie in the next one. -/
open Finset SimpleGraph
namespace AssocThird.Tree
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def layer (u : V) (k : ℕ) : Finset V :=
  univ.filter (fun v => G.dist u v=k)

omit [DecidableRel G.Adj] in
@[simp] theorem mem_layer (u v : V) (k : ℕ) : v∈layer G u k ↔ G.dist u v=k := by simp [layer]

noncomputable def totalLayer (k : ℕ) : ℕ := ∑ u, (layer G u k).card

omit [Fintype V] [DecidableRel G.Adj] in
private theorem predecessor (tree : G.IsTree) {u v : V} {k : ℕ} (dist : G.dist u v=k+1) :
    ∃! w, G.Adj v w ∧ G.dist u w=k := by
  obtain ⟨q,hq,len⟩:=tree.connected.exists_path_of_dist v u
  have hlen : q.length=k+1 := len.trans ((G.dist_comm ..).trans dist)
  cases q with
  | nil => simp at hlen
  | @cons a b _ ab p =>
    have pl : p.length=k := by simpa using hlen
    have pb : G.dist b u≤k := pl ▸ G.dist_le p
    have ba := tree.dist_eq_dist_add_one_of_adj u ab
    have good : G.dist u b=k := by rw [G.dist_comm (u:=b) (v:=u)] at pb;omega
    refine ⟨b,⟨ab,good⟩,?_⟩
    intro c hc
    obtain ⟨t,ht,tl⟩:=tree.connected.exists_path_of_dist c u
    have L : t.length=k := tl.trans ((G.dist_comm ..).trans hc.2)
    let q' := t.cons hc.1
    have hl' : q'.length=G.dist v u := by simpa [q',L] using hlen.symm.trans len
    have path' := q'.isPath_of_length_eq_dist hl'
    have eq := (tree.existsUnique_path v u).unique path' hq
    simpa only [q',Walk.snd_cons] using congrArg Walk.snd eq

theorem layer_step (tree : G.IsTree) (u : V) {k : ℕ} (positive : 1≤k) :
    (layer G u (k+1)).card = ∑ v∈layer G u k, (G.degree v-1) := by
  classical
  let A := layer G u k
  let B := layer G u (k+1)
  have left (v : V) (hv : v∈A) : ((G.neighborFinset v).filter (·∈B)).card=G.degree v-1 := by
    have dist : G.dist u v=k := (mem_layer ..).mp hv
    obtain ⟨w,⟨vw,wd⟩,only⟩:=predecessor G tree (k:=k-1) (u:=u) (v:=v) (by omega)
    have eq : (G.neighborFinset v).filter (·∈B)=(G.neighborFinset v).erase w := by
      ext x
      simp only [mem_filter,mem_erase,mem_neighborFinset,B,mem_layer]
      constructor
      · rintro ⟨adj,h⟩; exact ⟨fun e=>by subst x;omega,adj⟩
      · rintro ⟨ne,adj⟩
        have alt:=tree.dist_eq_dist_add_one_of_adj u adj
        exact ⟨adj,by by_contra h;exact ne (only x ⟨adj,by omega⟩)⟩
    rw [eq,card_erase_of_mem ((G.mem_neighborFinset ..).mpr vw),card_neighborFinset_eq_degree]
  have right (w : V) (hw : w∈B) : (A.filter (fun v=>G.Adj v w)).card=1 := by
    obtain ⟨v,⟨wv,dv⟩,only⟩:=predecessor G tree ((mem_layer ..).mp hw)
    apply card_eq_one.mpr
    refine ⟨v,?_⟩
    ext x
    simp only [mem_filter,mem_singleton,A,mem_layer]
    constructor
    · rintro ⟨dx,xw⟩;exact only x ⟨xw.symm,dx⟩
    · rintro rfl;exact ⟨dv,wv.symm⟩
  calc
    (layer G u (k+1)).card = ∑ w∈B, (A.filter (fun v=>G.Adj v w)).card := by
      exact (sum_congr rfl (fun w hw=>right w hw)).trans (by simp [B]) |>.symm
    _ = ∑ w∈B, ∑ v∈A, (if G.Adj v w then (1:ℕ) else 0) := by simp
    _ = ∑ v∈A, ∑ w∈B, (if G.Adj v w then (1:ℕ) else 0) := sum_comm
    _ = ∑ v∈A, (G.degree v-1) := by
      apply sum_congr rfl
      intro v hv
      have f : B.filter (G.Adj v)=(G.neighborFinset v).filter (·∈B) := by ext x;simp [and_comm]
      simpa only [sum_boole,Nat.cast_id,f] using left v hv

end AssocThird.Tree
#print axioms AssocThird.Tree.layer_step
