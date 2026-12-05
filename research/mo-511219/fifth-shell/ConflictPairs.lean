import CleanGeometry
open Classical Finset OMA.S_mo_511219 AssocCuts
namespace AssocFar

noncomputable def conflictPairs {n : ℕ} (T : Tri n) : Finset (Finset (Diag n)) :=
  (T.val.powersetCard 2).filter (fun E=>∃a∈E,∃b∈E,Crosses (replacement T a) (replacement T b))

end AssocFar
