import Mathlib

open Finset
namespace Convex49Count

/-- The circle count in the next row follows by deleting one site.  The integer
index k is the number of sites strictly inside a triple's circumcircle. -/
theorem deletion_row (n : ℕ) (c : ℕ → ℤ) (base : c 0 = (n:ℤ)-2)
    (step : ∀k, k+4≤n →
      (n:ℤ)*(((k:ℤ)+1)*(n-k-3)) = ((n:ℤ)-3-k)*c k+((k:ℤ)+1)*c (k+1)) :
    ∀j, j+3≤n → c j = ((j:ℤ)+1)*(n-j-2) := by
  intro j
  induction j with
  | zero => simpa using fun (_ : 0+3≤n) => base
  | succ k ih =>
    intro bound
    have recurrence :=  step k (by omega)
    rw [ih (by omega)] at recurrence
    push_cast
    have hx : ((k:ℤ)+1)*(c (k+1)-((k+1:ℤ)+1)*(n-(k+1:ℤ)-2))=0 := by
      linear_combination -recurrence
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by positivity))

/-- Numerator of the single-order bound for a triple with j interior sites. -/
def weight (j K : ℕ) : ℕ := if j<K then 2*(48-j)+(K-j) else 0

def circles (j : ℕ) : ℕ := (j+1)*(47-j)

noncomputable def event (K : ℕ) : ℝ := ∑ j ∈ range 22,
  (weight j K : ℝ) * ((circles j : ℝ) / ((48-j:ℕ):ℝ))

theorem numerator_exact (j : ℕ) (hj : j<22) :
    27*weight j 22+2*(∑ K∈range 22,weight j K)=(48-j)*(160-5*j) := by
  interval_cases j <;> decide

theorem aggregate_exact : 27*event 22+2*(∑K∈range 22,event K)=786830 := by
  let z (j : ℕ) : ℝ := (circles j : ℝ) / ((48-j:ℕ):ℝ)
  change 27*(∑j∈range 22,(weight j 22:ℝ)*z j)+
    2*(∑K∈range 22,∑j∈range 22,(weight j K:ℝ)*z j)=_
  rw [Finset.sum_comm (s := range 22) (t := range 22),
      Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  calc
    _ = ∑j∈range 22,(((160-5*j:ℕ)*circles j:ℕ):ℝ) := by
      apply sum_congr rfl
      intro j hj
      have eqn := numerator_exact j (mem_range.mp hj)
      have realEq : 27*(weight j 22:ℝ)+2*∑K∈range 22,(weight j K:ℝ) =
          ((48-j:ℕ):ℝ)*((160-5*j:ℕ):ℝ) := by exact_mod_cast eqn
      rw [←Finset.sum_mul, ←mul_assoc, ←mul_assoc, ←add_mul, realEq]
      have hj' := mem_range.mp hj
      have hn : ((48-j:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show 48-j≠0 by omega)
      dsimp [z]
      push_cast
      field_simp
    _ = _ := by
      norm_cast

/-- The circle sweep supplies the real-valued level bound for each K.
The total palette mass is the number of apex/triangle incidences. -/
theorem palette {α : Type*} (A : Finset α) (m : α → ℕ)
    (cap : ∀i∈A,m i≤48) (mass : ∑i∈A,m i=49*1128)
    (level : ∀K≤22, ((∑i∈A,(m i+K-48):ℕ):ℝ) ≤ event K) :
    ∑i∈A,(m i).choose 2 ≤ 1084315 := by
  have cell (x : ℕ) (hx : x≤48) :
      2*x.choose 2 ≤ 25*x +27*(x+22-48)+
        2*(∑K∈range 22,(x+K-48)) := by
    interval_cases x <;> decide
  have total := sum_le_sum (fun i hi => cell (m i) (cap i hi))
  simp only [sum_add_distrib,←mul_sum] at total
  rw [mass] at total
  rw [Finset.sum_comm (s := A) (t := range 22)] at total
  have top := level 22 le_rfl
  have lower := sum_le_sum (s := range 22) (fun K hk => level K (Nat.le_of_lt (mem_range.mp hk)))
  have tt : 2*((∑i∈A,(m i).choose 2:ℕ):ℝ) ≤ 25*(49*1128) +
      27*((∑i∈A,(m i+22-48):ℕ):ℝ) + 2*(∑K∈range 22,((∑i∈A,(m i+K-48):ℕ):ℝ)) := by
    exact_mod_cast total
  have ans : ((∑i∈A,(m i).choose 2:ℕ):ℝ) ≤ 1084315 := by linarith [aggregate_exact]
  exact_mod_cast ans

theorem chord_total (e : Fin 24 → ℕ)
    (bound : ∀i,e i≤49*min 23 (2*i.val+1)) : ∑i,e i≤20580 := by
  apply (sum_le_sum (fun i _ => bound i)).trans
  decide

theorem rainbow {L E good : ℕ} (hl : L≤1084315) (he : E≤20580)
    (cover : 5*1906884 ≤ 5*good+5*L+163*E+35*18424) : 22693≤good := by omega

end Convex49Count
#print axioms Convex49Count.deletion_row
#print axioms Convex49Count.numerator_exact
#print axioms Convex49Count.aggregate_exact
#print axioms Convex49Count.palette
#print axioms Convex49Count.chord_total
#print axioms Convex49Count.rainbow
