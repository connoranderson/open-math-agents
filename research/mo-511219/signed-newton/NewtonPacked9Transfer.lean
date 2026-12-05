import NewtonPacked9
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonPacked9
open PolygonShell.Finite9 PolygonShell.NonagonSix PolygonShell.NewtonFootprints
set_option maxRecDepth 40000
theorem rep_bound (r:Fin 27) (ok:cert r) : |contribution (catalog.vertex (rep r)) 5 (row (rep r))| ≤ 252 := by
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
  change |contribution (catalog.vertex (rep r)) 5 (catalog.vertex (rep r)).val| ≤ _
  rw [eq];exact ok.2.2
theorem permuted (e : Equiv.Perm (Fin 429)) (g : Diag 9 ↪ Diag 9)
    (rows : ∀i,(row i).map g=row (e i)) (i) :
    contribution (catalog.vertex (e i)) 5 (row (e i))=contribution (catalog.vertex i) 5 (row i) := by
  rw [←rows i]
  apply contribution_map g
  exact fun A _ k=>Sixth.labels_permute catalog (by decide) e g rows i A k

theorem all_roots (ok : ∀r,cert r) (T:Tri 9) : |contribution T 5 T.val|≤252 := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  change |contribution (catalog.vertex i) 5 (row i)|≤252
  have eq:=orbit (fun i=>contribution (catalog.vertex i) 5 (row i))
      (permuted rotate rotateD rows_rot) (permuted reflect reflectD rows_ref) i
  rw [eq];exact rep_bound _ (ok _)
end PolygonShell.NewtonPacked9
#print axioms PolygonShell.NewtonPacked9.all_roots
