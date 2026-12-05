import PolymerGeometry
import FanEnumeration
import Mathlib.Analysis.Complex.Basic

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonShell
noncomputable section
namespace PolygonPolymer

theorem activity_singleton {n} (hn : 3≤n) (T : Tri n) {a} (ha : a∈T.val) :
    activity T {a}=Polynomial.X := by
  obtain ⟨v,hv,h⟩:=RankFour.tables hn T {a} (singleton_subset_iff.mpr ha) (by simp)
  have eq : v=(1,0) := by simpa [RankFour.allowed] using hv
  subst v
  ext k
  simp [coeff_activity,h,Polynomial.coeff_X,eq_comm]

theorem activity_of_model {n m} (T : Tri n) (U : Tri m) (f : Diag m ↪ Diag n)
    (model : FaceModel T U f) (S) (hs : S⊆U.val) : activity T (S.map f)=activity U S := by
  apply Polynomial.coe_injective ℕ
  simpa only [activity_series] using model.prof S hs

theorem eval_activity_one {n} (T : Tri n) (S) :
    (activity T S).eval 1=(targets T S).card := by
  classical
  simp [activity,Polynomial.eval_finsetSum]

theorem activity_mass {n} (hn : 3≤n) (T : Tri n) (S) (sub : S⊆T.val) (con : linked T S) :
    (targets T S).card≤catalan (S.card+1) := by
  obtain ⟨m,U,f,sz,labels,model⟩:=connected_model n hn T S sub con
  have same:=congrArg (Polynomial.eval 1) (activity_of_model T U f model U.val Subset.rfl)
  rw [labels,eval_activity_one,eval_activity_one] at same
  rw [same,←AssocEnum.triangulation_count (S.card+1),←show m=S.card+1+2 by omega]
  have : Finite (Tri m) := by unfold Tri; infer_instance
  rw [←Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (Set.subset_univ _) |>.trans_eq (Set.ncard_univ _)

theorem catalan_bound {t : ℕ} (ht : 1≤t) : catalan (t+1)≤2*4^(t-1) := by
  have step (j : ℕ) : catalan (j+1)≤4*catalan j := by
    have e:=Nat.succ_mul_centralBinom_succ j
    rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at e
    have eq : (j+2)*catalan (j+1)=2*(2*j+1)*catalan j := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j)
      nlinarith only [e]
    have bound : (j+2)*catalan (j+1) ≤ (j+2)*(4*catalan j) := by
      rw [eq]
      nlinarith only [Nat.zero_le (catalan j)]
    exact Nat.le_of_mul_le_mul_left bound (by omega)
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  induction s with
  | zero => change catalan (1+1) ≤ 2; simp [catalan_succ,Fin.sum_univ_two]
  | succ s ih =>
    simp only [Nat.add_sub_cancel,Nat.succ_eq_add_one] at ih ⊢
    calc
      _ ≤ 4*catalan (s+1+1) := step _
      _ ≤ _ := by rw [pow_succ]; omega

theorem activity_norm_le {n} (hn : 2≤n) (T : Tri n) (S) (z : ℂ) (hz : ‖z‖≤1) :
    ‖(activity T S).eval₂ (Nat.castRingHom ℂ) z‖≤(targets T S).card*‖z‖^S.card := by
  classical
  rw [activity,Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_pow,Polynomial.eval₂_X]
  calc
    _ ≤ ∑V∈targets T S, ‖z^(assoc n).dist T V‖ := norm_sum_le _ _
    _ ≤ ∑_V∈targets T S, ‖z‖^S.card := by
      apply sum_le_sum
      intro V hv
      have h : (assoc n).Reachable T V ∧ T.val\V.val=S := (mem_filter.mp hv).2
      rw [norm_pow]
      apply pow_le_pow_of_le_one (norm_nonneg _) hz
      simpa only [←h.2] using AssocMarked.deleted_le_dist hn h.1
    _ = _ := by simp

theorem norm_connected {n} (hn : 3≤n) (T : Tri n) (S) (sub : S⊆T.val) (con : linked T S)
    (z : ℂ) (hz : ‖z‖≤1) :
    ‖(activity T S).eval₂ (Nat.castRingHom ℂ) z‖≤2*4^(S.card-1)*‖z‖^S.card := by
  apply (activity_norm_le (by omega) T S z hz).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (activity_mass hn T S sub con).trans (catalan_bound (card_pos.mpr con.1))

end PolygonPolymer
#print axioms PolygonPolymer.activity_singleton
#print axioms PolygonPolymer.norm_connected
