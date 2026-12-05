import OctagonSixData

open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.OctagonSix
open PolygonShell.Octagon PolygonShell.Fifth
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem soon_eq (i : Fin 132) (certi : cert i) (P : Finset (Fin 5)) :
    nextCount (catalog.vertex i) (P.map (labels i))=(soon i (encode P):ℤ) := by
  rw [nextCount,certi.1,card_map]
  apply congrArg (fun x:ℕ => (x:ℤ))
  apply catalog.count_at
  intro j
  obtain ⟨reach,dt⟩:=metric i j
  change (((assoc 8).Reachable _ _ ∧ (assoc 8).dist _ _=P.card+1) ∧ row i\row j=P.map (labels i)) ↔ byte i j=_
  rw [dt,diff_cert_all,Finset.map_inj,bits_encode]
  have mk : bits (mask i j)=P ↔ mask i j=encode P :=
    ⟨fun e=>by rw [←e,encode_bits],fun e=>by rw [e,bits_encode]⟩
  rw [mk,Fin.ext_iff]
  change ((_ ∧ byte i j/32=P.card+1) ∧ byte i j%32=(encode P).val) ↔ _
  have small:=(encode P).isLt
  constructor
  · rintro ⟨⟨_,d⟩,m⟩;omega
  · intro h;exact ⟨⟨reach,by omega⟩,by omega⟩

theorem delay_weight_eq (i : Fin 132) (ci : cert i) (P : Finset (Fin 5)) :
    nextWeight (catalog.vertex i) (P.map (labels i))=nextW i P := by
  unfold nextWeight
  rw [BooleanDiff.diff_map]
  apply BooleanDiff.congr_on
  intro A _;exact soon_eq i ci A

noncomputable def geo (T : Tri 8) : ℤ×ℤ×ℤ×ℕ×ℕ×ℕ :=
  ((h T T.val:ℤ),quintic T T.val,Sixth.fiveDelay (minWeight T) (nextWeight T) T.val,
    residual T T.val 5,residual T T.val 6,residual T T.val 7)

theorem profile_of (i : Fin 132) (ci : cert i) : geo (catalog.vertex i)=classes[(idClass[i.val]!).val]! := by
  have q : Sixth.fiveDelay (minWeight (catalog.vertex i)) (nextWeight (catalog.vertex i)) (row i)=
      Sixth.fiveDelay (weight i) (nextW i) univ := by
    exact Sixth.fiveDelay_map (labels i) (fun A _=>weight_eq i A) (fun A _=>delay_weight_eq i ci A)
  change ((h (catalog.vertex i) (row i):ℤ),quintic _ (row i),Sixth.fiveDelay _ _ (row i),
    residual _ (row i) 5,residual _ (row i) 6,residual _ (row i) 7)=_
  rw [h_eq,quintic_eq,q,residual_full,residual_full,residual_full]
  exact ci.2

def options (h z v : ℤ) : Prop :=
  ∃t : Fin 11,h=classes[t.val]!.1 ∧ z=classes[t.val]!.2.1 ∧ v=classes[t.val]!.2.2.1

theorem transfer {n} (hc : ∀i,cert i) (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=5) (con : linked T S) :
    options (h T S) (quintic T S) (Sixth.fiveDelay (minWeight T) (nextWeight T) S) := by
  obtain ⟨m,U,f,dim,lab,model⟩:=connected_model n hn T S sub con
  obtain rfl : m=8:=by omega
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 U
  have e:=profile_of i (hc i)
  have w:=fun A (a : A⊆(catalog.vertex i).val)=>minWeight_map model a
  have v:=fun A (a : A⊆(catalog.vertex i).val)=>nextWeight_map model a
  rw [←lab,model.h_eq Subset.rfl,quintic_map model Subset.rfl,Sixth.fiveDelay_map f w v]
  refine ⟨idClass[i.val]!,congrArg Prod.fst e,congrArg (fun q=>q.2.1) e,congrArg (fun q=>q.2.2.1) e⟩

end PolygonShell.OctagonSix
#print axioms PolygonShell.OctagonSix.transfer
