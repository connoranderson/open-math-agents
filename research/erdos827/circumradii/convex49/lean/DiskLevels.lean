import Mathlib

open Finset
namespace DiskLevels

noncomputable def weight (N K j : ℝ) : ℝ := (K-j)/(N-j)

theorem weight_mem {N K j : ℝ} (jK : j≤K) (KN : K<N) :
    0≤weight N K j ∧ weight N K j≤1 := by
  have pos : 0 < N-j := by linarith
  exact ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩

theorem weight_antitone {N K i j : ℝ} (ij : i≤j) (jK : j≤K) (KN : K<N) :
    weight N K j ≤ weight N K i := by
  unfold weight
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr ij) (sub_nonneg.mpr KN.le)]

/-- The weighted bound when the whole angular sweep stays below level K. -/
theorem low_peak {N K P q m jumps : ℝ} (sz : m=N-q) (PK : P≤K) (KN : K<N)
    (variation : P-q≤jumps) : K-q ≤ weight N K P*m+(1-weight N K P)*jumps := by
  have hw := (weight_mem PK KN).2
  have h := mul_le_mul_of_nonneg_left variation (sub_nonneg.mpr hw)
  have eq : weight N K P*m+(1-weight N K P)*(P-q)=K-q := by
    unfold weight
    rw [sz]
    have ne : N-P≠0 := by linarith
    field_simp
    ring
  linarith

/-- Turn a circular sweep's variation and level-crossing bounds into a
bound for the excess size of a single radius class. Lambda is half the
absolute depth jump at a double event and j counts strictly interior points. -/
theorem weighted_hinge {ι : Type*} [DecidableEq ι] (events : Finset ι)
    (j lam : ι → ℝ) (N K P q : ℝ) (Klt : K<N)
    (num : (events.card:ℝ)=N-q) (bounds : ∀i∈events, 0≤lam i ∧ lam i≤1 ∧ j i≤P)
    (sweep : K≤P → K-q ≤ ∑i ∈ events.filter (fun i => j i<K),lam i)
    (variation : P-q ≤ ∑i∈events,lam i) :
    max (K-q) 0 ≤ ∑i ∈ events.filter (fun i => j i<K),
      (lam i+(1-lam i)*weight N K (j i)) := by
  classical
  have member {i} (hi : i∈events.filter (fun i => j i<K)) := mem_filter.mp hi
  have nonnegative : 0 ≤ ∑i ∈ events.filter (fun i => j i<K),
      (lam i+(1-lam i)*weight N K (j i)) := by
    apply sum_nonneg
    intro i hi
    obtain ⟨ie,ik⟩ := member hi
    exact add_nonneg (bounds i ie).1 (mul_nonneg (sub_nonneg.mpr (bounds i ie).2.1) (weight_mem ik.le Klt).1)
  apply max_le _ nonnegative
  rcases le_or_gt K P with kp|pk
  · apply (sweep kp).trans
    apply sum_le_sum
    intro i hi
    obtain ⟨ie,ik⟩ := member hi
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bounds i ie).2.1) (weight_mem ik.le Klt).1)
  · have allLow : events.filter (fun i => j i<K) = events :=
      filter_true_of_mem (fun i hi => (bounds i hi).2.2.trans_lt pk)
    rw [allLow]
    have lower := low_peak num pk.le Klt variation
    have expand : (∑i∈events, (lam i+(1-lam i)*weight N K P)) =
        weight N K P*(events.card:ℝ)+(1-weight N K P)*(∑i∈events,lam i) := by
      calc _ = ∑i∈events,(weight N K P+(1-weight N K P)*lam i) := by
                    apply sum_congr rfl
                    intros
                    ring
           _ = _ := by rw [sum_add_distrib,←mul_sum];simp [nsmul_eq_mul,mul_comm]
    rw [←expand] at lower
    refine lower.trans (sum_le_sum fun i hi => ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (weight_antitone (bounds i hi).2.2 pk.le Klt)
      (sub_nonneg.mpr (bounds i hi).2.1)) _

/-- At most two units of double-jump mass across the three choices of apex. -/
theorem triangle_weight {a b c w : ℝ} (total : a+b+c≤2) (w1 : w≤1) :
    (a+(1-a)*w)+(b+(1-b)*w)+(c+(1-c)*w) ≤ 2+w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr total) (sub_nonneg.mpr w1)]

/-- Signed jumps around a circumtriangle are the three cyclic differences of
the signed crossings of its three chord pairs. Direction signs lie in [-1,1]. -/
theorem cyclic_jump {s t u : ℝ} (hs : |s|≤1) (ht : |t|≤1) (hu : |u|≤1) :
    |s-t|+|t-u|+|u-s|≤4 := by
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

end DiskLevels
#print axioms DiskLevels.weighted_hinge
#print axioms DiskLevels.triangle_weight
#print axioms DiskLevels.cyclic_jump
