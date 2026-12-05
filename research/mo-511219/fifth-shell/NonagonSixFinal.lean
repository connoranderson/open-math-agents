import NonagonSixChecks
import NonagonSixOutcome
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NonagonSix
open PolygonShell.Finite9 PolygonShell.Fifth

theorem profile_eq (i : Fin 429) : geoProfile (catalog.vertex i)=classData[(tag i).1.val]! :=
  profile_of mask_all count_all class_all i

theorem sextic_sharp {n} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val)
    (sz : S.card=6) (con : linked T S) : allowed (h T S) (Sixth.six (minWeight T) S) :=
  sharp_of mask_all count_all class_all hn T S sub sz con

end PolygonShell.NonagonSix
#print axioms PolygonShell.NonagonSix.sextic_sharp
