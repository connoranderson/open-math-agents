import FourthPathSupport
import TreeShapeCounts

open Classical Finset SimpleGraph OMA.S_mo_511219 AssocThird.Tree
namespace AssocDual

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem local_degree_two {S : Finset G.edgeSet} (cap : ∀v,G.degree v ≤ 3) (zero : (centers G S).card = 0) :
    ∀v,(S ∩ incident G v).card ≤ 2 := by
  classical
  intro v
  by_contra! large
  have inc := card_le_card (inter_subset_right (s₁:=S) (s₂:=incident G v))
  have deg := cap v
  rw [incident_card] at inc
  have equal : S ∩ incident G v = incident G v := eq_of_subset_of_card_le inter_subset_right
    (by rw [incident_card]; omega)
  have sub : incident G v ⊆ S := equal ▸ inter_subset_left
  have mem : v ∈ centers G S := mem_filter.mpr ⟨mem_univ _,by omega,sub⟩
  exact (notMem_empty v) (card_eq_zero.mp zero ▸ mem)

theorem five_paths_bound {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    (treeClass (graph T) 5 4).card ≤ 2 * PolygonShell.fourPaths T := by
  classical
  let G := graph T
  let F : Finset (Finset G.edgeSet) := univ.filter (fun S => realizes G S 5)
  have spec (S) : S∈F ↔ realizes G S 5 := by simp [F]
  have sub : treeClass G 5 4 ⊆ F := by
    intro S hs
    obtain ⟨mem,linked,ct⟩ := mem_filter.mp hs
    have sz := (mem_powersetCard.mp mem).2
    have center := contacts_centers hn T S linked
    change (meetingPairs G S).card=4 at ct
    rw [ct,sz] at center
    change 4 = 5 - 1 + (centers G S).card at center
    have degree := local_degree_two G (subcubic T) (show (centers G S).card=0 by omega)
    obtain ⟨u,v,w,hp,eq⟩ := pathSupport_of_linked G (isTree hn T) linked degree
    exact (spec _).mpr ⟨u,v,w,hp,(support_card G hp).symm.trans (eq ▸ sz),eq⟩
  have bounds := card_le_card sub
  have five := ordered_supports G (isTree hn T) 5 (by decide) F spec
  have four := four_path_count G (isTree hn T)
  have grow := layer_growth G (isTree hn T) 2 (subcubic T) (k:=4) (by decide)
  have eq : totalLayer G 4 = 2*PolygonShell.fourPaths T := by
    rw [fourPaths_eq]
    exact four
  change totalLayer G 5 ≤ _ at grow
  change (treeClass G 5 4).card ≤ 2 * PolygonShell.fourPaths T
  omega

end AssocDual

namespace PolygonShell.Fifth
theorem five_paths_le {n : ℕ} (hn : 3 ≤ n) (T : Tri n) : connectedClass T 5 4 ≤ 2 * fourPaths T := by
  rw [AssocDual.class_eq]
  exact AssocDual.five_paths_bound hn T
end PolygonShell.Fifth

#print axioms PolygonShell.Fifth.five_paths_le
