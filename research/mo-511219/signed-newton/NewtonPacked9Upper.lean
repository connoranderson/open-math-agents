import NewtonPacked9Transfer
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonPacked9
open PolygonShell.Finite9 PolygonShell.NonagonSix PolygonShell.NewtonFootprints
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000
theorem value_eq (r:Fin 27) (ok:cert r) : contribution (catalog.vertex (rep r)) 5 (row (rep r))=BooleanDiff.diff (fun A=>polySix (fun j=>(fast r A j:ℤ))) univ := by
  have cf (P:Finset (Fin 6)) (k:ℕ) : count r P k=residual (catalog.vertex (rep r)) (P.map (label r)) k := by
    symm
    apply count_packed catalog (rep r) (label r) encode (mask r) (dist r) 512 histWords[r.val]! (by decide) (metric r) _ ok.1 P k
    intro j X
    change row (rep r)\row j=X.map (label r) ↔ _
    rw [show row (rep r)\row j=(bits (mask r j)).map (label r) from mask_all r j,map_inj]
    exact ⟨fun e=>by rw [←e,encode_bits],fun e=>by rw [e,bits_encode]⟩
  have eq:=six_from_counts (catalog.vertex (rep r)) (label r) (row_labels r) (count r) cf
  have ar (A) (j:Fin 7) : fast r A j.val=∑P∈A.powerset,count r P j.val:=by
    simpa only [bits_encode] using ok.2.1 (encode A) j
  rw [prepared 6 (count r) (fast r) ar] at eq
  exact eq
def upOK (r:Fin 27):Prop:=BooleanDiff.diff (fun A=>polySix (fun j=>(fast r A j:ℤ))) univ=classData[r.val]!.2.1
instance (r:Fin 27):Decidable (upOK r):=by unfold upOK;infer_instance
theorem more_upper (allOk:∀r,cert r) (up:∀r,upOK r) (T:Tri 9) :
    contribution T 5 T.val ≤18+(if h T T.val=5 then 234 else 0) :=by
  classical
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  change contribution (catalog.vertex i) 5 (row i)≤_
  have eq:=orbit (fun i=>contribution (catalog.vertex i) 5 (row i))
      (permuted rotate rotateD rows_rot) (permuted reflect reflectD rows_ref) i
  rw [eq,value_eq _ (allOk _),up]
  have hrow:=congrArg Prod.fst (NonagonSix.profile_eq i)
  change ((h (catalog.vertex i) (catalog.vertex i).val):ℤ)=(classData[(tag i).1.val]!).1 at hrow
  have data:∀r:Fin 27,(classData[r.val]!).2.1≤18+(if (classData[r.val]!).1=5 then 234 else 0):=by decide
  have hcomp : h (catalog.vertex i) (catalog.vertex i).val=5 ↔ (classData[(tag i).1.val]!).1=5:=by omega
  rw [if_congr hcomp rfl rfl]
  exact data _
end PolygonShell.NewtonPacked9
#print axioms PolygonShell.NewtonPacked9.more_upper
