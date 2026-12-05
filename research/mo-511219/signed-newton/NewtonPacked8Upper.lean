import NewtonPacked8Transfer
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonPacked8
open PolygonShell.Octagon PolygonShell.NewtonFootprints
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000
theorem value_eq (r:Fin 132) (ok:cert r) : contribution (catalog.vertex r) 5 (row r)=BooleanDiff.diff (fun A=>polySix (fun j=>(fast r A j:ℤ))) univ := by
  have cf (P:Finset (Fin 5)) (k:ℕ) : count r P k=residual (catalog.vertex r) (P.map (labels r)) k := by
    symm
    apply count_packed catalog r (labels r) encode (mask r) (dist r) 512 histWords[r.val]! (by decide) (metric r) _ ok.1 P k
    intro j X
    change row r\row j=X.map (labels r) ↔ _
    rw [show row r\row j=(bits (mask r j)).map (labels r) from diff_cert_all r j,map_inj]
    exact ⟨fun e=>by rw [←e,encode_bits],fun e=>by rw [e,bits_encode]⟩
  have eq:=six_from_counts (catalog.vertex r) (labels r) (rfl) (count r) cf
  have ar (A) (j:Fin 7) : fast r A j.val=∑P∈A.powerset,count r P j.val:=by
    simpa only [bits_encode] using ok.2.1 (encode A) j
  rw [prepared 5 (count r) (fast r) ar] at eq
  exact eq
def upOK (r:Fin 132):Prop:=BooleanDiff.diff (fun A=>polySix (fun j=>(fast r A j:ℤ))) univ≤30
instance (r:Fin 132):Decidable (upOK r):=by unfold upOK;infer_instance
theorem more_upper (allOk:∀r,cert r) (up:∀r,upOK r) (T:Tri 8) : contribution T 5 T.val≤30 :=by
  obtain ⟨r,rfl⟩:=catalog.vertex_bijective.2 T
  change contribution (catalog.vertex r) 5 (row r)≤30
  rw [value_eq r (allOk r)]
  exact up r
end PolygonShell.NewtonPacked8
#print axioms PolygonShell.NewtonPacked8.more_upper
