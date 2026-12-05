import Mathlib

open Finset
namespace ConvexRainbow

/-- A radius class with m edges on N sites has 2(N-m) units of degree deficit.
Every choice of 2k distinct sites detects at least 2(k+m-N)_+ degree-two sites. -/
theorem local_hinge {α : Type*} [DecidableEq α] (X U : Finset α) (D : α→ℕ)
    (N k m : ℕ) (sub : U⊆X) (size : X.card=N) (near : U.card=2*k)
    (cap : ∀x∈X,D x≤2) (degreeSum : ∑x∈X,D x=2*m) :
    2*(m+k-N)≤(U.filter (fun x=>D x=2)).card := by
  have sumEq : (∑x∈X,D x)+(∑x∈X,(2-D x))=2*N := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _x∈X,(2:ℕ) := by
        apply sum_congr rfl
        intro x hx
        have := cap x hx
        omega
      _ = _ := by simp [size,mul_comm]
  have one : ∀x∈U, 1≤(if D x=2 then 1 else 0)+(2-D x) := by
    intro x hx
    have := cap x (sub hx)
    split_ifs <;> omega
  have lower := sum_le_sum one
  rw [sum_add_distrib,←card_filter] at lower
  simp only [sum_const,nsmul_eq_mul,mul_one] at lower
  have unionDef : ∑x∈U,(2-D x) ≤ ∑x∈X,(2-D x) := sum_le_sum_of_subset sub
  rw [degreeSum] at sumEq
  change U.card≤(U.filter (fun x=>D x=2)).card+∑x∈U,(2-D x) at lower
  rw [near] at lower
  omega

/-- Sum the local link degree estimate, using the chord-incidence double count. -/
theorem cumulative {α : Type*} (A : Finset α) (m cost : α→ℕ) (N k totalE : ℕ)
    (localBound : ∀i∈A, 2*(m i+k-N)≤cost i)
    (incidence : ∑i∈A,cost i=2*totalE) :
    ∑i∈A,(m i+k-N)≤totalE := by
  have b:=sum_le_sum localBound
  rw [←mul_sum,incidence] at b
  omega

theorem chord_prefix (e : ℕ→ℕ) (size : ∀j<19,e j≤40*(j+1)) (k : ℕ) (hk : k≤19) :
    ∑j∈range k,e j≤20*k*(k+1) := by
  have h:=sum_le_sum (s:=range k) (fun j hj=>size j (by have:=mem_range.mp hj;omega))
  have eq : (∑j∈range k,40*(j+1))=20*k*(k+1) := by
    clear h
    induction k with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih (by omega)]
      ring
  exact h.trans_eq eq

theorem palette_forty {α : Type*} (A : Finset α) (m : α→ℕ)
    (cap : ∀i∈A,m i≤39) (mass : ∑i∈A,m i=29640)
    (hinge : ∀k≤19,∑i∈A,(m i+k-39)≤20*k*(k+1)) :
    ∑i∈A,(m i).choose 2≤406980 := by
  have cell (x : ℕ) (hx : x≤39) :
      2*x.choose 2 ≤ 19*x +21*(x+19-39)+2*(∑k∈range 19,(x+k-39)) := by
    interval_cases x <;> decide
  have total:=sum_le_sum (fun i hi=>cell (m i) (cap i hi))
  simp only [sum_add_distrib,←mul_sum] at total
  rw [mass,sum_comm (s:=A) (t:=range 19)] at total
  have top:=hinge 19 le_rfl
  have sides:=sum_le_sum (s:=range 19) (fun k hk=>hinge k (by have:=mem_range.mp hk;omega))
  have c : (∑k∈range 19,20*k*(k+1))=45600 := by decide
  rw [c] at sides
  omega

/-- The macroscopic inputs are the shadow incidence bound, its triple-degree
lower bound, the wedge injection and the partition into shadow and singleton conflicts. -/
theorem rainbow_forty {L E D G H covered good : ℕ} (hl : L≤406980) (he : E≤7980)
    (poor : D≤E) (shadow : 5*G+2*H≤180*D) (degrees : 12*D≤H+6*9880)
    (wedges : 2*E≤9880+covered) (cover : 658008+2*E+covered≤good+G+L) :
    380≤good := by omega

end ConvexRainbow
#print axioms ConvexRainbow.local_hinge
#print axioms ConvexRainbow.cumulative
#print axioms ConvexRainbow.chord_prefix
#print axioms ConvexRainbow.palette_forty
#print axioms ConvexRainbow.rainbow_forty
