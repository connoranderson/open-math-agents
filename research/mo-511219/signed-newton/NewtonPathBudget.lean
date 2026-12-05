import FourthFivePaths
import ClusterSizes
import FourthForks
import ThirdShellAll

open Classical Finset SimpleGraph OMA.S_mo_511219 AssocThird.Tree
namespace AssocDual
theorem six_paths_bound {n : ℕ} (hn : 3 ≤ n) (T : Tri n) :
    (treeClass (graph T) 6 5).card ≤ 4 * PolygonShell.fourPaths T := by
  classical
  let G := graph T
  let F : Finset (Finset G.edgeSet) := univ.filter (fun S => realizes G S 6)
  have spec (S) : S∈F ↔ realizes G S 6 := by simp [F]
  have sub : treeClass G 6 5 ⊆ F := by
    intro S hs
    obtain ⟨mem,linked,ct⟩ := mem_filter.mp hs
    have sz := (mem_powersetCard.mp mem).2
    have center := contacts_centers hn T S linked
    change (meetingPairs G S).card=5 at ct
    rw [ct,sz] at center
    change 5 = 6 - 1 + (centers G S).card at center
    have degree := local_degree_two G (subcubic T) (show (centers G S).card=0 by omega)
    obtain ⟨u,v,w,hp,eq⟩ := pathSupport_of_linked G (isTree hn T) linked degree
    exact (spec _).mpr ⟨u,v,w,hp,(support_card G hp).symm.trans (eq ▸ sz),eq⟩
  have bounds := card_le_card sub
  have five := ordered_supports G (isTree hn T) 6 (by decide) F spec
  have four := four_path_count G (isTree hn T)
  have grow := layer_growth G (isTree hn T) 2 (subcubic T) (k:=4) (by decide)
  have eq : totalLayer G 4 = 2*PolygonShell.fourPaths T := by
    rw [fourPaths_eq]
    exact four
  have grow5 := layer_growth G (isTree hn T) 2 (subcubic T) (k:=5) (by decide)
  change totalLayer G 6 ≤ _ at grow5
  change totalLayer G 5 ≤ _ at grow
  change (treeClass G 6 5).card ≤ 4 * PolygonShell.fourPaths T
  omega

end AssocDual

namespace PolygonShell.ClusterSizes
open PolygonShell.Fifth AssocCuts AssocFar
theorem six_paths_le {n} (hn:3≤n) (T:Tri n) : connectedClass T 6 5≤4*fourPaths T :=by
  rw [AssocDual.class_eq];exact AssocDual.six_paths_bound hn T

theorem four_count {n} (hn:3≤n) (T:Tri n) : (family T 4).card≤fourPaths T+connectedClass T 4 4 :=by
  classical
  let P:=(T.val.powersetCard 4).filter (fun S=>linked T S ∧ h T S=3)
  let Q:=(T.val.powersetCard 4).filter (fun S=>linked T S ∧ h T S=4)
  have inc:family T 4⊆P∪Q:=by
    intro S hs
    obtain ⟨mem,con⟩:=mem_filter.mp hs
    obtain ⟨sub,sz⟩:=mem_powersetCard.mp mem
    obtain ⟨m,U,f,dim,lab,model⟩:=connected_model n hn T S sub con
    obtain rfl:m=7:=by omega
    have eq:h T S=h U U.val:=lab ▸ model.h_eq Subset.rfl
    have q:=Heptagon.corrections U
    have choice:h U U.val=3 ∨ h U U.val=4:=by
      rcases q with h|h|h|h <;> simp only [Prod.mk.injEq] at h <;> omega
    rcases choice with a|a
    · exact mem_union_left Q (mem_filter.mpr ⟨mem,con,eq.trans a⟩)
    · exact mem_union_right P (mem_filter.mpr ⟨mem,con,eq.trans a⟩)
  exact (card_le_card inc).trans (card_union_le P Q)

theorem short_populations {n} (hn:3≤n) (T:Tri n) (rank:3≤T.val.card) :
    (family T 4).card≤8*T.val.card ∧ (family T 5).card≤40*T.val.card ∧
    (family T 6).card≤240*T.val.card ∧ connectedClass T 6 5≤20*T.val.card :=by
  have tr:=dual_tree_budget hn T rank
  have w:=tr.paths
  have b:=tr.stars
  have f:=tr.extensions
  have fork:=four_forks_le hn T
  have c:=four_count hn T
  have u:=step T 4 (by decide)
  have v:=step T 5 (by decide)
  change (family T 5).card≤5*(family T 4).card at u
  change (family T 6).card≤6*(family T 5).card at v
  have y:=six_paths_le hn T
  omega
end PolygonShell.ClusterSizes
#print axioms PolygonShell.ClusterSizes.short_populations
