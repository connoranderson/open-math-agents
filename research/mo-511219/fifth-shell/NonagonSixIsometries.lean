import SixthGeometryTransport
import NonagonSixData

open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NonagonSix
open PolygonShell.Finite9
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def orderedMap (f : Fin 9→Fin 9) (d : Diag 9) : Diag 9 :=
  if d.1≤d.2 then (min (f d.1) (f d.2),max (f d.1) (f d.2)) else
    (max (f d.1) (f d.2),min (f d.1) (f d.2))

def rotateD : Diag 9 ↪ Diag 9 :=
  ⟨orderedMap (fun a=>a+1),show ∀a b : Diag 9, _ → a=b by decide⟩
def reflectD : Diag 9 ↪ Diag 9 :=
  ⟨orderedMap (fun a=> -a),show ∀a b : Diag 9, _ → a=b by decide⟩
theorem rows_rot : ∀i:Fin 429,(row i).map rotateD=row (rot i) := by decide
theorem rows_ref : ∀i:Fin 429,(row i).map reflectD=row (ref i) := by decide

theorem orbit {β : Type*} (q : Fin 429→β) (qr : ∀i,q (rot i)=q i) (qf : ∀i,q (ref i)=q i)
    (i : Fin 429) : q i=q (rep (tag i).1) := by
  have pwr (j : Fin 429) (t : ℕ) : q (rot^[t] j)=q j := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',qr,ih]
  let r:=(tag i).1
  let b:=(tag i).2.2
  have e : rot^[(tag i).2.1] (if b then ref (rep r) else rep r)=i :=
    (row_ok i).2.2.2.2.2.2.2.2.2
  calc
    q i = q (if b then ref (rep r) else rep r) := (congrArg q e.symm).trans (pwr ..)
    _ = q (rep r) := by cases b <;> simp [qf]

end PolygonShell.NonagonSix
#print axioms PolygonShell.NonagonSix.rows_rot
