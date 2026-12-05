import ConflictPairs
open Classical Finset OMA.S_mo_511219 AssocFar
namespace PolygonShell
theorem conflicts_two {n : ℕ} (T : Tri n) : conflictPairs T ⊆ T.val.powersetCard 2 := by
  unfold conflictPairs
  exact filter_subset _ _
end PolygonShell
