import SixthCumulants
import SmallFlipMetric

open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Sixth
open PolygonShell.Fifth
variable {n N : ℕ}

private theorem dist_mono (e : (assoc n) ≃g (assoc n)) {u v : Tri n}
    (h : (assoc n).Reachable u v) : (assoc n).dist (e u) (e v) ≤ (assoc n).dist u v := by
  obtain ⟨w,hw⟩:=h.exists_walk_length_eq_dist
  simpa [hw] using (assoc n).dist_le (w.map e.toHom)

theorem labels_permute (C : Catalog n N) (hn : 2≤n) (e : Equiv.Perm (Fin N)) (g : Diag n ↪ Diag n)
    (rows : ∀i,(C.row i).map g=C.row (e i)) (i : Fin N) (S : Finset (Diag n)) (k : ℕ) :
    residual (C.vertex (e i)) (S.map g) k=residual (C.vertex i) S k := by
  classical
  let f:=(C.equiv.symm.trans e).trans C.equiv
  have act (j : Fin N) : f (C.vertex j)=C.vertex (e j) := by
    change C.equiv (e (C.equiv.symm (C.equiv j)))=C.equiv (e j)
    simp
  have vals (V : Tri n) : (f V).val=V.val.map g := by
    obtain ⟨j,rfl⟩:=C.vertex_bijective.2 V
    rw [act];exact (rows j).symm
  let iso : (assoc n) ≃g (assoc n) := {
    toEquiv := f
    map_rel_iff' := by
      intro U V
      obtain ⟨u,rfl⟩:=C.vertex_bijective.2 U
      obtain ⟨v,rfl⟩:=C.vertex_bijective.2 V
      rw [act,act,C.adj_iff hn,C.adj_iff hn,←rows u,←rows v,←Finset.map_sdiff,card_map]}
  have mapped (V : Tri n) : residualProp (C.vertex (e i)) (S.map g) k (f V) ↔ residualProp (C.vertex i) S k V := by
    have inc : C.vertex (e i)=iso (C.vertex i):=(act i).symm
    have reach : (assoc n).Reachable (iso (C.vertex i)) (iso V) ↔ (assoc n).Reachable (C.vertex i) V :=
      ⟨fun h=>by simpa using h.map iso.symm.toHom, fun h=>h.map iso.toHom⟩
    have dist (h : (assoc n).Reachable (C.vertex i) V) :
        (assoc n).dist (iso (C.vertex i)) (iso V)=(assoc n).dist (C.vertex i) V := by
      apply le_antisymm (dist_mono iso h)
      simpa using dist_mono iso.symm (h.map iso.toHom)
    unfold residualProp
    change ((_ ∧ _) ∧ (C.vertex (e i)).val\(f V).val=S.map g) ↔ _
    rw [show (C.vertex (e i)).val=(C.vertex i).val.map g from (rows i).symm,vals,←Finset.map_sdiff,map_inj]
    change (((assoc n).Reachable (C.vertex (e i)) (iso V) ∧ (assoc n).dist (C.vertex (e i)) (iso V)=k) ∧ _) ↔ _
    rw [inc,reach]
    by_cases h : (assoc n).Reachable (C.vertex i) V
    · rw [dist h]
    · simp [h]
  symm
  apply Set.ncard_congr (fun V _=>f V)
  · exact fun V h=>(mapped V).2 h
  · exact fun _ _ _ _ h=>f.injective h
  · intro V h
    refine ⟨f.symm V,(mapped _).1 ?_,f.apply_symm_apply V⟩
    simpa using h

theorem minWeight_permute (C : Catalog n N) (hn : 2≤n) (e : Equiv.Perm (Fin N)) (g : Diag n ↪ Diag n)
    (rows : ∀i,(C.row i).map g=C.row (e i)) (i : Fin N) (S : Finset (Diag n)) :
    minWeight (C.vertex (e i)) (S.map g)=minWeight (C.vertex i) S := by
  unfold minWeight
  rw [BooleanDiff.diff_map]
  apply BooleanDiff.congr_on;intro A _
  simp [minimum,labels_permute C hn e g rows i A]

theorem nextWeight_permute (C : Catalog n N) (hn : 2≤n) (e : Equiv.Perm (Fin N)) (g : Diag n ↪ Diag n)
    (rows : ∀i,(C.row i).map g=C.row (e i)) (i : Fin N) (S : Finset (Diag n)) :
    nextWeight (C.vertex (e i)) (S.map g)=nextWeight (C.vertex i) S := by
  unfold nextWeight
  rw [BooleanDiff.diff_map]
  apply BooleanDiff.congr_on;intro A _
  simp [nextCount,labels_permute C hn e g rows i A]

end PolygonShell.Sixth
#print axioms PolygonShell.Sixth.minWeight_permute
