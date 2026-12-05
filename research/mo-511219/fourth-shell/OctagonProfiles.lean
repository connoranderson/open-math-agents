import OctagonProfileCheck
import OctagonTransfer

open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Octagon
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
noncomputable def profile (T : Tri 8) : Profile :=
  ((h T T.val:ℤ),residual T T.val 5,residual T T.val 6,residual T T.val 7,Fifth.quintic T T.val)

theorem residual_full (i : Fin 132) (k : ℕ) :
    residual (catalog.vertex i) (row i) k=fullCount i k := by
  apply catalog.count_at
  intro j
  obtain ⟨reach,dt⟩:=metric i j
  change (((assoc 8).Reachable (catalog.vertex i) (catalog.vertex j) ∧ _=k) ∧ row i \ row j=row i) ↔ byte i j=31+32*k
  rw [dt,diff_cert_all]
  change ((_ ∧ dist i j=k) ∧ (bits (mask i j)).map (labels i)=univ.map (labels i)) ↔ _
  rw [Finset.map_inj]
  have all : ∀m : Fin 32,bits m=univ ↔ m.val=31 := by decide
  rw [all]
  change ((_ ∧ byte i j/32=k) ∧ byte i j%32=31) ↔ _
  exact ⟨fun e=>by obtain ⟨⟨_,x⟩,y⟩:=e;omega,fun e=>⟨⟨reach,by omega⟩,by omega⟩⟩

theorem profile_eq (i : Fin 132) : profile (catalog.vertex i)=classes[(classId[i.val]!).val]! := by
  rw [←profile_cert_all]
  change ((h (catalog.vertex i) (row i):ℤ),residual _ (row i) 5,residual _ (row i) 6,
    residual _ (row i) 7,Fifth.quintic _ (row i))=_
  rw [h_eq,residual_full,residual_full,residual_full,quintic_eq]
  rfl

theorem profile_population (t : Fin 11) :
    Set.ncard {U : Tri 8 | profile U=classes[t.val]!}=populations[t.val]! := by
  rw [catalog.count_at (fun i=>classId[i.val]! = t) (fun i=>by
    rw [profile_eq]; exact ⟨unique_class _ _,fun eq=>congrArg (fun q:Fin 11=>classes[q.val]!) eq⟩),population_check]
end PolygonShell.Octagon
#print axioms PolygonShell.Octagon.profile_eq
#print axioms PolygonShell.Octagon.profile_population
