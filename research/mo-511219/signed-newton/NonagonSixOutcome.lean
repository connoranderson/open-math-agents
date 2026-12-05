import NonagonSixTransfer

open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NonagonSix
open PolygonShell.Finite9 PolygonShell.Fifth

variable (hm : ∀r j,maskOK r j) (hc : ∀r m,countOK r m) (hcl : ∀r,classOK r)
include hm hc hcl

theorem profile_of (i : Fin 429) : geoProfile (catalog.vertex i)=classData[(tag i).1.val]! := by
  have eq := orbit (fun j=>geoProfile (catalog.vertex j))
    (geo_permute rotate rotateD rows_rot) (geo_permute reflect reflectD rows_ref) i
  exact eq.trans (rep_profile _ (hm _) (hc _) (hcl _))

theorem root_of (T : Tri 9) : ∃r:Fin 27,geoProfile T=classData[r.val]! := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  exact ⟨(tag i).1,profile_of hm hc hcl i⟩

def allowed (h v : ℤ) : Prop :=
  (h=5 ∧ (v=(6) ∨ v=(12) ∨ v=(24) ∨ v=(30) ∨ v=(60) ∨ v=(84) ∨ v=(252))) ∨
  (h=6 ∧ (v=(-30) ∨ v=(-12) ∨ v=(-6))) ∨
  (h=7 ∧ (v=(6) ∨ v=(12) ∨ v=(18)))
instance (h v : ℤ) : Decidable (allowed h v) := by unfold allowed;infer_instance

theorem options_of (T : Tri 9) : allowed (h T T.val) (Sixth.six (minWeight T) T.val) := by
  obtain ⟨r,eq⟩:=root_of hm hc hcl T
  have cert : ∀i : Fin 27,allowed (classData[i.val]!).1 (classData[i.val]!).2.1 := by decide
  have result:=cert r
  rw [←eq] at result
  exact result

theorem sharp_of {n} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val)
    (sz : S.card=6) (con : linked T S) : allowed (h T S) (Sixth.six (minWeight T) S) := by
  obtain ⟨m,U,f,dim,lab,model⟩:=connected_model n hn T S sub con
  obtain rfl : m=9:=by omega
  have w : ∀A⊆U.val,minWeight T (A.map f)=minWeight U A := fun _ a=>minWeight_map model a
  rw [←lab,Sixth.six_map f w,model.h_eq Subset.rfl]
  exact options_of hm hc hcl U

end PolygonShell.NonagonSix
#print axioms PolygonShell.NonagonSix.sharp_of
