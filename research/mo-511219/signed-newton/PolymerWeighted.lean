import PolymerActivity
import LinearSeriesMass

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
noncomputable section
namespace PolygonPolymer

def realSeries : Polynomial ℕ →+* PowerSeries ℝ :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Nat.castRingHom ℝ))

@[simp] theorem coeff_realSeries (p : Polynomial ℕ) (j) :
    PowerSeries.coeff j (realSeries p)=(p.coeff j : ℝ) := by
  simp [realSeries,Polynomial.coeff_coe]

theorem mass_realSeries (r : ℝ) (hr : 0≤r) (M : ℕ) (p : Polynomial ℕ) :
    LinearShell.mass r M (realSeries p)≤p.eval₂ (Nat.castRingHom ℝ) r := by
  classical
  rw [Polynomial.eval₂_eq_sum_range' (n:=max M p.natDegree+1) _ (by omega) r]
  simp only [LinearShell.mass,LinearShell.term,coeff_realSeries,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _=>by positivity)

theorem activity_weighted {n} (hn : 3≤n) (T : Tri n) (S) (sub : S⊆T.val) (con : linked T S)
    (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (M : ℕ) :
    LinearShell.mass r M (realSeries (activity T S))≤2*4^(S.card-1)*r^S.card := by
  apply (mass_realSeries r hr M (activity T S)).trans
  rw [activity,Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_pow,Polynomial.eval₂_X]
  calc
    _ ≤ ∑_V∈targets T S,r^S.card := by
      apply sum_le_sum
      intro V hv
      have h : (assoc n).Reachable T V ∧ T.val\V.val=S := (mem_filter.mp hv).2
      apply pow_le_pow_of_le_one hr hr1
      simpa only [←h.2] using AssocMarked.deleted_le_dist (by omega : 2≤n) h.1
    _ = (targets T S).card*r^S.card := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
      exact_mod_cast (activity_mass hn T S sub con).trans (catalan_bound (card_pos.mpr con.1))

end PolygonPolymer
#print axioms PolygonPolymer.activity_weighted
