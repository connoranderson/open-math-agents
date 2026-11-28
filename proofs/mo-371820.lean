import OMAStatements.S_mo_371820

namespace OMA.S_mo_371820
noncomputable section

private theorem scalar_concave (k : ℝ) (hk : 0 < k) : ConcaveOn ℝ (Set.Ici 0) (individual k) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hx' : 0 < 1+k*x := by positivity
  have hy' : 0 < 1+k*y := by positivity
  have hm : 0 < 1+k*(a*x+b*y) := by positivity
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx hx'.le)))
    (Set.mem_Ioi.mpr (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hy hy'.le))) ha hb hab
  change a*Real.log _ + b*Real.log _ ≤ Real.log (a*_+b*_) at hlog
  change a*Real.log _ + b*Real.log _ ≤ Real.log (1+(a*x+b*y)/(1+k*(a*x+b*y)))
  apply hlog.trans
  have hpos : 0 < a*(1+x/(1+k*x))+b*(1+y/(1+k*y)) := by
    nlinarith [mul_nonneg ha (div_nonneg hx hx'.le), mul_nonneg hb (div_nonneg hy hy'.le)]
  apply Real.log_le_log hpos
  have gap : (1+(a*x+b*y)/(1+k*(a*x+b*y))) -
      (a*(1+x/(1+k*x))+b*(1+y/(1+k*y))) =
      a*b*k*(x-y)^2 / ((1+k*x)*(1+k*y)*(1+k*(a*x+b*y))) := by
    have hb' : b=1-a := by linarith
    field_simp
    rw [hb']
    ring
  have hnon : 0 ≤ a*b*k*(x-y)^2 / ((1+k*x)*(1+k*y)*(1+k*(a*x+b*y))) := by positivity
  linarith [gap]

end
end OMA.S_mo_371820

namespace OMA.S_mo_371820
open Finset
noncomputable section

private theorem feasibleConvex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Allocation m) :
    Convex ℝ (feasible A p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),fun k => ?_⟩
  change ∑ i, A k i*(a*x i+b*y i) ≤ p k
  calc
    _ = a*(∑ i, A k i*x i)+b*(∑ i, A k i*y i) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ a*p k+b*p k := add_le_add (mul_le_mul_of_nonneg_left (hx.2 k) ha)
      (mul_le_mul_of_nonneg_left (hy.2 k) hb)
    _ = p k := by rw [← add_mul,hab,one_mul]

private theorem upperConcave {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Allocation m)
    (β : Matrix (Fin n) (Fin n) ℝ) (hβ : ∀ i j, 0 < β i j) :
    ConcaveOn ℝ (feasible A p) (upper β) := by
  refine ⟨feasibleConvex A p,?_⟩
  intro x hx y hy a b ha hb hab
  change a*(∑ i, _) + b*(∑ i, _) ≤ ∑ i, individual (β i i) (a*x i+b*y i)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => (scalar_concave _ (hβ i i)).2 (hx.1 i) (hy.1 i) ha hb hab)

private theorem compare {n : ℕ} (β : Matrix (Fin n) (Fin n) ℝ)
    (hβ : ∀ i j, 0 < β i j) (x : Allocation n) (hx : ∀ i, 0 ≤ x i) :
    rate β x ≤ upper β x ∧ (x ≠ 0 → upper β x < ∑ i, Real.log (1+x i)) := by
  have hn (i : Fin n) : 0 < 1+β i i*x i := by nlinarith [mul_nonneg (hβ i i).le (hx i)]
  have hd (i : Fin n) : β i i*x i ≤ ∑ j, β j i*x j :=
    Finset.single_le_sum (f := fun j => β j i*x j) (fun j _ => mul_nonneg (hβ j i).le (hx j))
      (Finset.mem_univ i)
  constructor
  · apply Finset.sum_le_sum
    intro i _
    change Real.log (1+x i/(1+∑ j, β j i*x j)) ≤ Real.log (1+x i/(1+β i i*x i))
    have ht : 0 < 1+∑ j, β j i*x j := lt_of_lt_of_le (hn i) (by linarith [hd i])
    apply Real.log_le_log (by linarith [div_nonneg (hx i) ht.le])
    exact add_le_add_right (div_le_div_of_nonneg_left (hx i) (hn i) (by linarith [hd i])) _
  · intro h
    have hu : ∃ i, 0 < x i := by
      by_contra! nh
      exact h (funext (fun i => le_antisymm (nh i) (hx i)))
    obtain ⟨i,hi⟩ := hu
    apply Finset.sum_lt_sum
    · intro j _
      change Real.log (1+x j/(1+β j j*x j)) ≤ Real.log (1+x j)
      apply Real.log_le_log (by linarith [div_nonneg (hx j) (hn j).le])
      exact add_le_add_right (div_le_self (hx j) (by nlinarith [mul_nonneg (hβ j j).le (hx j)])) _
    · refine ⟨i,Finset.mem_univ _,?_⟩
      change Real.log (1+x i/(1+β i i*x i)) < Real.log (1+x i)
      apply Real.log_lt_log (by linarith [div_nonneg hi.le (hn i).le])
      exact add_lt_add_right (div_lt_self hi (by nlinarith [mul_pos (hβ i i) hi])) _

private theorem axis {n : ℕ} (β : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (t : ℝ) :
    rate β (Pi.single i t) = individual (β i i) t := by
  classical
  rw [rate,Finset.sum_eq_single i]
  · simp [Pi.single_apply,individual, mul_ite]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

end
end OMA.S_mo_371820

open OMA.S_mo_371820 in
theorem OMA.solution : type_of% @OMA.S_mo_371820.main := by
  intro m n A p β hβ
  refine ⟨upperConcave A p β hβ,fun x hx => compare β hβ x hx.1,?_⟩
  intro h h0 hupper i t ht
  have hx (j : Fin n) : 0 ≤ (Pi.single i t : Allocation n) j := by
    by_cases hj : j=i <;> simp [hj,ht]
  have hh := hupper (Pi.single i t) hx
  rw [axis,Finset.sum_eq_single i] at hh
  · simpa using hh
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,h0]
  · simp
