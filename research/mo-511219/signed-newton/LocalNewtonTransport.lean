import NewtonConnected
import SixthGeometryTransport
import PackedChart
open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonFootprints
noncomputable section

theorem raw_sum {n} (T:Tri n) (j) (S:Finset (Diag n)) :
   raw T j S=∑A∈S.powerset,(residual T A j:ℤ) := by
  simp only [raw,PolygonPolymer.partition,Polynomial.finsetSum_coeff,PolygonPolymer.coeff_activity,Nat.cast_sum]

theorem contribution_map {n m} {T:Tri n} {U:Tri m} (f:Diag m ↪ Diag n) {S:Finset (Diag m)}
    (e : ∀A⊆S,∀j,residual T (A.map f) j=residual U A j) (k) :
    contribution T k (S.map f)=contribution U k S := by
  rw [contribution,BooleanDiff.diff_map,contribution]
  apply BooleanDiff.congr_on
  intro A a
  have eq : (fun j=>raw T j (A.map f))=fun j=>raw U j A := by
    funext j
    rw [raw_sum,raw_sum,BooleanDiff.powerset_map,sum_map]
    apply sum_congr rfl
    intro R hr;exact_mod_cast e R ((mem_powerset.mp hr).trans a) j
  unfold moment;rw [eq]

theorem model_contribution {n m} {T:Tri n} {U:Tri m} {f:Diag m ↪ Diag n} (model:FaceModel T U f)
    {A:Finset (Diag m)} (sub:A⊆U.val) (k) : contribution T k (A.map f)=contribution U k A :=
  contribution_map f (fun _ h j=>model.residual_eq (h.trans sub) j) k

theorem logSix (f:ℕ→ℤ) : newtonInt f 5 =
    6*f 6-6*f 1*f 5-6*f 2*f 4-3*f 3^2+6*f 1^2*f 4+12*f 1*f 2*f 3+2*f 2^3-
    6*f 1^3*f 3-9*f 1^2*f 2^2+6*f 1^4*f 2-f 1^6 := by
  have l0 : newtonInt f 0=f 1 := by
    rw [newtonInt]
    norm_num [Fin.sum_univ_succ]
  have l1 : newtonInt f 1=2*f 2-f 1^2 := by
    rw [newtonInt]
    norm_num [Fin.sum_univ_succ,l0];ring
  have l2 : newtonInt f 2=3*f 3-3*f 1*f 2+f 1^3 := by
    rw [newtonInt]
    norm_num [Fin.sum_univ_succ,l0,l1];ring
  have l3 : newtonInt f 3=4*f 4-4*f 1*f 3-2*f 2^2+4*f 1^2*f 2-f 1^4 := by
    rw [newtonInt]
    norm_num [Fin.sum_univ_succ,l0,l1,l2];ring
  have l4 : newtonInt f 4=5*f 5-5*f 1*f 4-5*f 2*f 3+5*f 1^2*f 3+5*f 1*f 2^2-5*f 1^3*f 2+f 1^5 := by
    rw [newtonInt]
    norm_num [Fin.sum_univ_succ,l0,l1,l2,l3];ring
  rw [newtonInt]
  norm_num [Fin.sum_univ_succ,l0,l1,l2,l3,l4];ring

/-- On labelled deleted sets, chart arithmetic computes the native contribution. -/
theorem six_from_counts {n h} (T:Tri n) (f:Fin h ↪ Diag n) (labels:univ.map f=T.val)
    (counts:Finset (Fin h)→ℕ→ℕ)
    (ok : ∀P k, counts P k=residual T (P.map f) k) :
    contribution T 5 T.val=
      BooleanDiff.diff (fun A=>newtonInt (fun j=>∑P∈A.powerset,(counts P j:ℤ)) 5) univ := by
  rw [←labels,contribution,BooleanDiff.diff_map]
  apply BooleanDiff.congr_on
  intro A _
  unfold moment
  congr 1
  funext j
  rw [raw_sum,BooleanDiff.powerset_map,sum_map]
  exact sum_congr rfl (fun P _=>by exact_mod_cast (ok P j).symm)

end
end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.six_from_counts
