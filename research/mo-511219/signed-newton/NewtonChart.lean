import LocalNewtonTransport
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonFootprints
variable {n N:ℕ}
set_option maxHeartbeats 800000
/-- Closed expression for B₆ in the six ordinary coefficients. -/
def polySix (f:ℕ→ℤ) : ℤ :=
    6*f 6-6*f 1*f 5-6*f 2*f 4-3*f 3^2+6*f 1^2*f 4+12*f 1*f 2*f 3+2*f 2^3-
    6*f 1^3*f 3-9*f 1^2*f 2^2+6*f 1^4*f 2-f 1^6

def input (R:Fin N→Finset (Diag n)) (D:Fin N→Fin N→ℕ) (i:Fin N) (A:Finset (Diag n)) (k:ℕ) : ℤ :=
  (((univ.filter (fun j=>D i j=k)).filter (fun j=>R i\R j⊆A)).card:ℤ)

def chartCount (R:Fin N→Finset (Diag n)) (D:Fin N→Fin N→ℕ) (i:Fin N) : ℤ :=
  BooleanDiff.diff (fun A=>polySix (input R D i A)) (R i)

theorem count_chart (C:Catalog n N) (D:Fin N→Fin N→ℕ)
    (dist : ∀ i j,(assoc n).Reachable (C.vertex i) (C.vertex j) ∧ (assoc n).dist (C.vertex i) (C.vertex j)=D i j)
    (i:Fin N) : contribution (C.vertex i) 5 (C.row i)=chartCount C.row D i := by
  unfold contribution chartCount
  apply BooleanDiff.congr_on
  intro A _
  have poly : moment (C.vertex i) 5 A=polySix (fun j=>raw (C.vertex i) j A):=logSix _
  rw [poly]
  apply congrArg polySix
  funext k
  rw [raw_sum]
  let X:=univ.filter (fun j=>D i j=k)
  have eq (B : Finset (Diag n)) : residual (C.vertex i) B k=(X.filter (fun j=>C.row i\C.row j=B)).card := by
    rw [show X.filter (fun j=>C.row i\C.row j=B)=univ.filter (fun j=>D i j=k ∧ C.row i\C.row j=B) by
      ext j;simp [X]]
    apply C.count_at;intro j
    obtain ⟨reach,d⟩:=dist i j
    change ((assoc n).Reachable _ _ ∧ (assoc n).dist _ _=k) ∧ C.row i\C.row j=B ↔ _
    rw [d];tauto
  simp_rw [eq]
  rw [←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  simp [input,X]

end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.count_chart
