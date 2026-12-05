import NewtonRange
import NewtonSize4Final
import NewtonSize5Final
import NewtonSize6Final
import NewtonSize7Final
import NewtonPacked8Final
import NewtonPacked9Final

open OMA.S_mo_511219 PolygonPolymer PowerSeries LinearShell
namespace PolygonShell.NewtonFootprints

theorem native_sixth_bound {n} (hn:3≤n) (T:Tri n) :
    |coeff 6 (logDerivative (partitionUnit (by omega : 2≤n) T T.val))|≤250295*(T.val.card:ℝ) := by
  have eq:=moment_real (by omega : 2≤n) T 5 T.val
  rw [show 5+1=6 by decide] at eq
  have b:=moment_bound hn T (fun r hr U=>by
    fin_cases r
    · norm_num at hr
    · exact NewtonSize4Cert.cover U
    · exact NewtonSize5Cert.cover U
    · exact NewtonSize6Cert.cover U
    · exact NewtonSize7Cert.cover U
    · exact NewtonPacked8.cover U
    · exact NewtonPacked9.cover U)
  rw [←eq]
  exact_mod_cast b

end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.native_sixth_bound
