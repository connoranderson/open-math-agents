import OctagonSixChecks
import OctagonSixTransfer
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.OctagonSix
open PolygonShell.Octagon PolygonShell.Fifth

theorem profile_eq (i : Fin 132) : geo (catalog.vertex i)=classes[(idClass[i.val]!).val]! :=
  profile_of i (checked i)

theorem delay_sharp {n} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val)
    (sz : S.card=5) (con : linked T S) :
    options (h T S) (quintic T S) (Sixth.fiveDelay (minWeight T) (nextWeight T) S) :=
  transfer checked hn T S sub sz con

end PolygonShell.OctagonSix
#print axioms PolygonShell.OctagonSix.delay_sharp
