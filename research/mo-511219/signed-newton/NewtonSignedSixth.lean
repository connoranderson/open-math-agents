import Newton75
import NewtonUpperRange
import NewtonPacked8UpChecked
import NewtonPacked9UpChecked

open OMA.S_mo_511219 PolygonPolymer PowerSeries LinearShell
namespace PolygonShell.NewtonFootprints

theorem native_sixth_signed {n} (hn:3≤n) (T:Tri n) (rank:3≤T.val.card) :
    let p:=partitionUnit (by omega:2≤n) T T.val;
    -250295*(T.val.card:ℝ)≤coeff 6 (logDerivative p) ∧ coeff 6 (logDerivative p)≤13583*(T.val.card:ℝ) :=by
  have a:=native_sixth_bound hn T
  have sup:=upper13583 hn T rank
    (fun U=>(le_abs_self _).trans (NewtonSize4Cert.cover U))
    (fun U=>(le_abs_self _).trans (NewtonSize5Cert.cover U))
    (fun U=>(le_abs_self _).trans (NewtonSize6Cert.cover U))
    (fun U=>(le_abs_self _).trans (NewtonSize7Cert.cover U))
    (NewtonPacked8.more_upper NewtonPacked8.all NewtonPacked8.up_all)
    (NewtonPacked9.more_upper NewtonPacked9.all NewtonPacked9.up_all)
  have e:=moment_real (by omega : 2≤n) T 5 T.val
  change (moment T 5 T.val:ℝ)=coeff 6 (logDerivative (partitionUnit (by omega:2≤n) T T.val)) at e
  dsimp only
  constructor
  · simpa only [neg_mul] using (abs_le.mp a).1
  · rw [←e];exact_mod_cast sup

end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.native_sixth_signed
