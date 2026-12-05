import NonagonSixIsometries

open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NonagonSix
open PolygonShell.Finite9 PolygonShell.Fifth
set_option maxHeartbeats 1000000

theorem metric (r : Fin 27) (j : Fin 429) :
    (assoc 9).Reachable (catalog.vertex (rep r)) (catalog.vertex j) ∧
      (assoc 9).dist (catalog.vertex (rep r)) (catalog.vertex j)=dist r j := by
  have edges:=catalog.complete_neighbors (by decide) near (fun i=>(row_ok i).2.2.1) (fun i=>(row_ok i).2.2.2.1)
  have good : metricProp r := by simpa only [metricCase,zero_add,Nat.mod_eq_of_lt r.isLt] using all_metricCase r
  exact catalog.single_metric near edges (rep r) (dist r) good.1
    (fun i=>good.2.1 i (mem_univ _)) (fun i=>good.2.2.1 i (mem_univ _)) j

private theorem set_iff (r : Fin 27) (ok : ∀j,maskOK r j) (j : Fin 429) (P : Finset (Fin 6)) :
    row (rep r)\row j=P.map (label r) ↔ mask r j=encode P := by
  rw [show row (rep r)\row j=(bits (mask r j)).map (label r) from ok j,map_inj]
  exact ⟨fun h=>by rw [←h,encode_bits],fun h=>by rw [h,bits_encode]⟩

theorem min_eq (r : Fin 27) (maskOk : ∀j,maskOK r j) (cnt : ∀m,countOK r m) (P : Finset (Fin 6)) :
    minimum (catalog.vertex (rep r)) (P.map (label r))=fast r (encode P) := by
  rw [show fast r (encode P)=_ from cnt (encode P)]
  apply catalog.count_at
  intro j
  obtain ⟨reach,dt⟩:=metric r j
  change ((assoc 9).Reachable _ _ ∧ (assoc 9).dist _ _=(P.map (label r)).card) ∧
    row (rep r)\row j=P.map (label r) ↔ mask r j=encode P ∧ dist r j=(bits (encode P)).card
  rw [dt,card_map,set_iff r maskOk j,bits_encode]
  tauto

theorem full_residual (r : Fin 27) (maskOk : ∀j,maskOK r j) (k : ℕ) :
    residual (catalog.vertex (rep r)) (row (rep r)) k=fullCount r k := by
  apply catalog.count_at
  intro j
  obtain ⟨reach,dt⟩:=metric r j
  change ((assoc 9).Reachable _ _ ∧ (assoc 9).dist _ _=k) ∧ row (rep r)\row j=row (rep r) ↔
    mask r j=63 ∧ dist r j=k
  have e : (row (rep r)\row j=row (rep r))↔mask r j=63 := by
    simpa only [row_labels,show encode univ=63 by decide] using set_iff r maskOk j univ
  rw [dt,e];tauto

noncomputable def geoProfile (T : Tri 9) : ℤ×ℤ×ℕ×ℕ×ℕ×ℕ :=
  ((h T T.val:ℤ),Sixth.six (minWeight T) T.val,residual T T.val 6,residual T T.val 7,
    residual T T.val 8,residual T T.val 9)

theorem rep_profile (r : Fin 27) (mo : ∀j,maskOK r j) (co : ∀m,countOK r m) (cl : classOK r) :
    geoProfile (catalog.vertex (rep r))=classData[r.val]! := by
  let T:=catalog.vertex (rep r)
  have w (P : Finset (Fin 6)) : minWeight T (P.map (label r))=wt r P := by
    unfold minWeight
    rw [BooleanDiff.diff_map]
    apply BooleanDiff.congr_on; intro A _
    rw [min_eq r mo co]
  have pair : (h T T.val:ℤ)=contact r := by
    rw [←sum_two (by decide) T T.val Subset.rfl]
    change (∑A∈(row (rep r)).powersetCard 2,minWeight T A)=_
    rw [←row_labels,powersetCard_map,sum_map]
    exact sum_congr rfl (fun i _=>w i)
  have leading : Sixth.six (minWeight T) T.val=Sixth.six (wt r) univ := by
    change Sixth.six (minWeight T) (row (rep r))=_
    rw [←row_labels]
    exact Sixth.six_map (label r) (fun A _=>w A)
  change ((h T T.val:ℤ),Sixth.six (minWeight T) T.val,residual T T.val 6,residual T T.val 7,
    residual T T.val 8,residual T T.val 9)=_
  have rr (k : ℕ) : residual T T.val k=fullCount r k := full_residual r mo k
  rw [pair,leading,rr 6,rr 7,rr 8,rr 9]
  exact cl

theorem geo_permute (e : Equiv.Perm (Fin 429)) (g : Diag 9 ↪ Diag 9)
    (rows : ∀i,(row i).map g=row (e i)) (i : Fin 429) :
    geoProfile (catalog.vertex (e i))=geoProfile (catalog.vertex i) := by
  let T:=catalog.vertex i
  let V:=catalog.vertex (e i)
  have eq : T.val.map g=V.val:=rows i
  have w (A) : minWeight V (A.map g)=minWeight T A:=
    Sixth.minWeight_permute catalog (by decide) e g rows i A
  have pa : (h V V.val:ℤ)=(h T T.val:ℤ) := by
    rw [←sum_two (by decide) V V.val Subset.rfl,←sum_two (by decide) T T.val Subset.rfl,←eq,powersetCard_map,sum_map]
    exact sum_congr rfl (fun A _=>w A)
  have z : Sixth.six (minWeight V) V.val=Sixth.six (minWeight T) T.val := by
    rw [←eq];exact Sixth.six_map g (fun A _=>w A)
  have rr (k : ℕ) : residual V V.val k=residual T T.val k := by
    rw [←eq];exact Sixth.labels_permute catalog (by decide) e g rows i T.val k
  change ((h V V.val:ℤ),_,_,_,_,_)=((h T T.val:ℤ),_,_,_,_,_)
  rw [pa,z,rr,rr,rr,rr]

end PolygonShell.NonagonSix
#print axioms PolygonShell.NonagonSix.rep_profile
