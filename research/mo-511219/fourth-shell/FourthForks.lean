import FourthBranchCenters

open Classical Finset SimpleGraph OMA.S_mo_511219 AssocThird.Tree
namespace AssocDual

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def forkExtensions (v : V) : Finset (Finset G.edgeSet) :=
  (G.neighborFinset v).biUnion (fun w => ((incident G w) \ (incident G v)).image (fun e => insert e (incident G v)))

theorem forkExtensions_card (cap : ∀v,G.degree v ≤ 3) (v : V) : (forkExtensions G v).card ≤ 6 := by
  classical
  have localBound (w : V) (vw : w ∈ G.neighborFinset v) : ((incident G w) \ (incident G v)).card ≤ 2 := by
    let e : G.edgeSet := ⟨s(v,w),G.mem_edgeSet.mpr ((G.mem_neighborFinset ..).mp vw)⟩
    have ev : e ∈ incident G v := (mem_incident ..).mpr (Sym2.mem_mk_left v w)
    have ew : e ∈ incident G w := (mem_incident ..).mpr (Sym2.mem_mk_right v w)
    have sub : (incident G w) \ (incident G v) ⊆ (incident G w).erase e := by
      intro f hf
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hf).2 (eq ▸ ev),(mem_sdiff.mp hf).1⟩
    have h := card_le_card sub
    rw [card_erase_of_mem ew, incident_card] at h
    have := cap w
    omega
  calc
    (forkExtensions G v).card ≤ ∑w ∈ G.neighborFinset v, (((incident G w) \ (incident G v)).image
      (fun e => insert e (incident G v))).card := card_biUnion_le
    _ ≤ ∑ _w ∈ G.neighborFinset v, 2 := sum_le_sum fun w hw => card_image_le.trans (localBound w hw)
    _ ≤ 6 := by simp only [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]; have := cap v; omega

theorem mem_forkExtensions {S : Finset G.edgeSet} (v : V) (hv : v ∈ centers G S) (sz : S.card=4)
    (linked : edgeLinked G S) : S ∈ forkExtensions G v := by
  classical
  obtain ⟨deg,sub⟩ := (mem_filter.mp hv).2
  have cs : (incident G v).card=3 := (incident_card G v).trans deg
  have rest : (S \ incident G v).card = 1 := by rw [card_sdiff_of_subset sub,sz,cs]
  obtain ⟨e,eq⟩ := card_eq_one.mp rest
  have er : e ∈ S \ incident G v := eq ▸ mem_singleton_self e
  have ne := (mem_sdiff.mp er).2
  have all : incident G v ∪ {e} = S := by rw [←eq,union_sdiff_of_subset sub]
  obtain ⟨f,hf,g,hg,fg⟩ := linked.2 (incident G v) {e} all (by simpa using ne)
    (card_pos.mp (by omega)) (singleton_nonempty _)
  obtain rfl := mem_singleton.mp hg
  obtain ⟨_,w,wf,we⟩ := lineGraph_adj_iff_exists.mp fg
  have vf := (mem_incident G v f).mp hf
  have vw : v ≠ w := fun eq => ne ((mem_incident G v _).mpr (eq ▸ we))
  have feq := (Sym2.mem_and_mem_iff vw).mp ⟨vf,wf⟩
  have adj := G.mem_edgeSet.mp (feq ▸ f.prop)
  apply mem_biUnion.mpr
  refine ⟨w,(G.mem_neighborFinset ..).mpr adj,mem_image.mpr ⟨_,mem_sdiff.mpr ⟨(mem_incident G w _).mpr we,ne⟩,?_⟩⟩
  simpa only [union_singleton] using all

theorem forks_bound {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    (treeClass (graph T) 4 4).card ≤ 6 * branchCount (graph T) := by
  classical
  let G := graph T
  let branches := univ.filter (fun v => G.degree v=3)
  have sub : treeClass G 4 4 ⊆ branches.biUnion (forkExtensions G) := by
    intro S hs
    obtain ⟨mem,linked,ct⟩ := mem_filter.mp hs
    have sz := (mem_powersetCard.mp mem).2
    have exactCount := contacts_centers hn T S linked
    change (meetingPairs G S).card = 4 at ct
    rw [ct,sz] at exactCount
    change 4 = 4 - 1 + (centers G S).card at exactCount
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (centers G S).card by omega)
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩,mem_forkExtensions G v hv sz linked⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑v ∈ branches,(forkExtensions G v).card := card_biUnion_le
    _ ≤ ∑_v ∈ branches,6 := sum_le_sum fun v _ => forkExtensions_card G (subcubic T) v
    _ = _ := by simp [branchCount, branches,G,mul_comm]

end AssocDual

namespace PolygonShell.Fifth
theorem four_forks_le {n : ℕ} (hn : 3 ≤ n) (T : Tri n) : connectedClass T 4 4 ≤ 6 * tripleClass T 3 := by
  rw [AssocDual.class_eq, AssocDual.native_stars hn]
  exact AssocDual.forks_bound hn T
end PolygonShell.Fifth

#print axioms PolygonShell.Fifth.four_forks_le
