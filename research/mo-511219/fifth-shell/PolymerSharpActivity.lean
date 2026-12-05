import PolymerWeighted
import PolymerInitial

open Classical Finset OMA.S_mo_511219 AssocFar AssocCuts PolygonShell
noncomputable section
namespace PolygonPolymer.Bernoulli

theorem pair_mass {n} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (size : S.card=2) : (targets T S).card≤2 := by
  obtain ⟨v,hv,counts⟩:=RankFour.tables hn T S sub (by omega)
  have h : v=(1,0) ∨ v=(2,0) := by simpa [size,RankFour.allowed] using hv
  have van : v.2=0 := by rcases h with rfl|rfl <;> rfl
  have lim : v.1≤2 := by rcases h with rfl|rfl <;> decide
  have exactProfile : activity T S=Polynomial.C v.1*Polynomial.X^2 := by
    ext k
    rw [coeff_activity,counts,van,size,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    split_ifs <;> simp
  rw [←eval_activity_one,exactProfile]
  simpa using lim

theorem catalan_sharp {h : ℕ} (lo : 3≤h) : catalan (h+1)≤4^(h-1) := by
  have step (j : ℕ) : catalan (j+1)≤4*catalan j := by
    have e:=Nat.succ_mul_centralBinom_succ j
    rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at e
    have eq : (j+2)*catalan (j+1)=2*(2*j+1)*catalan j := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j)
      nlinarith only [e]
    have bound : (j+2)*catalan (j+1) ≤ (j+2)*(4*catalan j) := by
      rw [eq];nlinarith only [Nat.zero_le (catalan j)]
    exact Nat.le_of_mul_le_mul_left bound (by omega)
  induction h,lo using Nat.le_induction with
  | base => rw [catalan_eq_centralBinom_div];decide
  | succ h lo ih =>
    have bound:=step (h+1)
    rw [show h+1-1=(h-1)+1 by omega,pow_succ]
    omega

theorem targets_sharp {n} (hn : 3≤n) (T : Tri n) (S) (sub : S⊆T.val) (con : linked T S) :
    (targets T S).card≤4^(S.card-1) := by
  have pos:=card_pos.mpr con.1
  by_cases small : S.card≤2
  · rcases (by omega : S.card=1 ∨ S.card=2) with one|two
    · obtain ⟨a,rfl⟩:=card_eq_one.mp one
      rw [←eval_activity_one,activity_singleton hn T (sub (mem_singleton_self a))];simp
    · have bound:=pair_mass hn T S sub two
      rw [two];omega
  · exact (activity_mass hn T S sub con).trans (catalan_sharp (by omega))

theorem weighted_sharp {n} (hn : 3≤n) (T : Tri n) (S) (sub : S⊆T.val) (con : linked T S)
    (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (M : ℕ) :
    LinearShell.mass r M (realSeries (activity T S))≤4^(S.card-1)*r^S.card := by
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
      exact_mod_cast targets_sharp hn T S sub con

end PolygonPolymer.Bernoulli
#print axioms PolygonPolymer.Bernoulli.pair_mass
#print axioms PolygonPolymer.Bernoulli.weighted_sharp
