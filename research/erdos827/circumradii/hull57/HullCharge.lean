import Mathlib

/-! Triple-degree and radius-class losses for the 57-site rainbow count. -/

open Finset
namespace HullFiftySeven

def penalty (d : ℕ) : ℤ :=
  116*((d.choose 2 : ℕ) : ℤ)+1740-580*d-54*((d:ℤ)-5-(if d=6 then 1 else 0))

def perClass (m : ℕ) : ℤ :=
  ((Finset.range 55).inf' (by decide) (fun d=>penalty d+435*(55-m-d:ℕ)))

theorem penalty_nonnegative (d : Fin 55) : 0≤penalty d := by
  revert d
  decide +kernel

/-- Each triangle is charged separately at its three apices. The first term
is 290 times the exact shadow loss at its actual triple degree. -/
theorem cost_le (m d : ℕ) (hd : d<55) :
    perClass m≤penalty d+435*(55-m-d:ℕ) := by
  exact inf'_le _ (mem_range.mpr hd)

theorem cost_nonnegative (m : ℕ) : 0≤perClass m := by
  apply le_inf'
  intro d hd
  have hp:=penalty_nonnegative ⟨d,mem_range.mp hd⟩
  change 0≤penalty d at hp
  positivity

/-- Writing the exact degree-six count before substituting the Johnson cut
inequality retains the cost of each individual triple degree. -/
theorem shadow_refined {G D t A cut N6 P : ℤ}
    (shadow : 20*G+8*A+cut≤20*(45*D+6*t))
    (johnson : 108*N6≤29*cut)
    (pdef : P=116*A-54*(4*D-5*t-N6)) :
    290*G+216*D+P≤290*45*D+2010*t := by omega

/-- The color of an apical triangle has m members in the whole fan. Every
potential compatible partner is among the other m-1 triangles. -/
theorem apical_cost (m d : ℕ) (hd : d<55) (uncovered : ℕ)
    (space : uncovered + d ≤ 54) (grade : uncovered + 1 ≤ m) :
    perClass m ≤ penalty d + 435*((54-d-uncovered : ℕ):ℤ) := by
  refine (cost_le m d hd).trans ?_
  have slack : 55 - m - d ≤ 54 - d - uncovered := by omega
  exact add_le_add_right (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr slack) (show (0:ℤ) ≤ 435 by decide)) _

/-- Integer dual certificate for every individual apex radius class. -/
theorem class_certificate (m : Fin 57) :
    4350*min m.val 1+4350*min m.val 2+97794*min m.val 3 ≤
      5*(m.val:ℤ)*perClass m.val+6344*m.val := by
  revert m
  decide +kernel

theorem total_certificate {α : Type*} (A : Finset α) (m : α→Fin 57) :
    4350*∑a∈A,(min (m a).val 1:ℤ) + 4350*∑a∈A,(min (m a).val 2:ℤ)
      +97794*∑a∈A,(min (m a).val 3:ℤ) ≤
    5*∑a∈A,((m a).val:ℤ)*perClass (m a).val +6344*∑a∈A,((m a).val:ℤ) := by
  have rows:=sum_le_sum (s:=A) (fun i _=>class_certificate (m i))
  push_cast at rows
  simp only [sum_add_distrib, mul_assoc, ← mul_sum] at rows
  exact rows

/-- The near sets use the two nearest, four nearest and six nearest outer
vertices. Occupancies are counts of distinct (near endpoint,radius) incidences. -/
theorem hull_fifteen {h D good cost mass u v w : ℤ}
    (hull : 15≤h) (poor : D+118*h≤44208) (massEq : mass=1540*h)
    (one : 56*h-111≤u) (two : 113*h-334≤v) (three : 171*h-669≤w)
    (rows : 4350*u+4350*v+97794*w≤5*cost+6344*mass)
    (charge : 870*4187106 + cost ≤ 870*good + 3*(11094*D+25500*29260)) :
    1797≤good := by omega

end HullFiftySeven
#print axioms HullFiftySeven.shadow_refined
#print axioms HullFiftySeven.apical_cost
#print axioms HullFiftySeven.class_certificate
#print axioms HullFiftySeven.total_certificate
#print axioms HullFiftySeven.hull_fifteen
