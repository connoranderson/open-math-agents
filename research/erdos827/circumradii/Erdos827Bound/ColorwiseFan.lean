import Erdos827Bound.Palette38
/-! A bound for the fan count when most of the saturated 58-edge classes
persist at an exceptional apex. -/
open Finset
namespace FanStability
variable {κ : Type*} [DecidableEq κ]

private theorem residual (h u d : ℕ) (lo : 8 ≤ h) (hi : h ≤ 47) (mass : h+u=29+d) :
    2*h.choose 2+36*u ≤ 812+75*d := by
  interval_cases h <;> norm_num [Nat.choose] <;> omega

def missingCost (e : ℕ) := e*(40-e)

theorem colorwise_fan (K A : Finset κ) (sub : A⊆K) (a28 : A.card=28) (r : κ) (hr : r∈K) (nr : r∉A)
    (m : κ → ℕ) (mass : (∑s∈K,m s)=1653) (hi : ∀s∈K,m s ≤ 58)
    (keep : ∀s∈A,21 ≤ m s) (halfLow : 8 ≤ m r) (partialBound : m r ≤ 47) (outside : ∀s∈K,s∉A → s≠r → m s ≤ 37) :
    2*(∑s∈K,(m s).choose 2)+(∑s∈A,missingCost (58-m s)) ≤ 2*46690 := by
  classical
  let R := (K\A).erase r
  let D := ∑s∈A,(58-m s)
  let U := ∑s∈R,m s
  have use (f : κ → ℕ) : (∑s∈K,f s)=(∑s∈A,f s)+f r+(∑s∈R,f s) := by
    have disj := sum_sdiff sub (f:=f) (M:=ℕ)
    have erase := sum_erase_add (K\A) f (mem_sdiff.mpr ⟨hr,nr⟩)
    change (∑s∈R,f s)+f r=_ at erase
    omega
  have supply : (∑s∈A,m s)+D=28*58 := by
    change (∑s∈A,m s)+(∑s∈A,(58-m s))=_
    rw [←sum_add_distrib,sum_const_nat (m:=58) (fun s hs => by have z:=hi s (sub hs);omega),a28]
  have remain : m r+U=29+D := by
    have h := use m
    change _=(_+m r)+U at h
    omega
  have hres := residual (m r) U D halfLow partialBound remain
  have weak (s : κ) (hs : s∈R) : 2*(m s).choose 2 ≤ 36*m s := by
    obtain ⟨ne,h⟩ := mem_erase.mp hs
    obtain ⟨p,q⟩ := mem_sdiff.mp h
    have hi := outside s p q ne
    generalize m s=t at *
    interval_cases t <;> decide
  have losing (s : κ) (hs : s∈A) : 2*(m s).choose 2+missingCost (58-m s)+75*(58-m s) ≤ 3306 := by
    have low := keep s hs
    have high := hi s (sub hs)
    generalize m s=t at *
    interval_cases t <;> decide
  have ow := sum_le_sum weak
  have full := sum_le_sum losing
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,a28] at full ow
  change 2*(∑s∈A,(m s).choose 2)+(∑s∈A,missingCost (58-m s))+75*D ≤ 28*3306 at full
  change 2*(∑s∈R,(m s).choose 2) ≤ 36*U at ow
  have sp := use (fun s => (m s).choose 2)
  change 2*(∑s∈K,(m s).choose 2)+(∑s∈A,missingCost (58-m s)) ≤ _
  omega


theorem cost_per_color {ι : Type*} (S : Finset ι) (d : ι → ℕ) (bounded : ∀i∈S,d i ≤ 37)
    (total : 2 ≤ ∑i∈S,d i) : 76 ≤ ∑i∈S,missingCost (d i) := by
  classical
  by_cases ex : ∃i∈S,2 ≤ d i
  · obtain ⟨i,hi,lo⟩ := ex
    have h := bounded i hi
    have cost : 76 ≤ missingCost (d i) := by
      generalize d i=v at *
      interval_cases v <;> decide
    exact cost.trans (single_le_sum (f:=fun i => missingCost (d i)) (fun _ _ => Nat.zero_le _) hi)
  · push Not at ex
    have h (i : ι) (hi : i∈S) : missingCost (d i)=39*d i := by
      have low := ex i hi
      generalize d i=v at *
      interval_cases v <;> decide
    have eq := sum_congr rfl h
    rw [← mul_sum] at eq
    omega

end FanStability
