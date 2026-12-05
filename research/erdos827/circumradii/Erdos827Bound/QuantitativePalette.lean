import Erdos827Bound.PaletteCover
/-! A bound for the fan count when most of the saturated 58-edge classes
persist at an exceptional apex. -/
open Finset
namespace FanStability
variable {κ : Type*} [DecidableEq κ]

private theorem residual (h u d : ℕ) (hi : h ≤ 40) (mass : h+u=29+d) :
    2*h.choose 2+21*u ≤ 812+68*d := by
  interval_cases h <;> norm_num [Nat.choose] <;> omega

theorem quantitative_fan (K A : Finset κ) (sub : A⊆K) (a28 : A.card=28) (r : κ) (hr : r∈K) (nr : r∉A)
    (m : κ → ℕ) (mass : (∑s∈K,m s)=1653) (hi : ∀s∈K,m s ≤ 58)
    (keep : ∀s∈A,36 ≤ m s) (partialBound : m r ≤ 40) (outside : ∀s∈K,s∉A → s≠r → m s ≤ 22) :
    2*(∑s∈K,(m s).choose 2)+25*(∑s∈A,(58-m s)) ≤ 2*46690 := by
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
  have hres := residual (m r) U D partialBound remain
  have weak (s : κ) (hs : s∈R) : 2*(m s).choose 2 ≤ 21*m s := by
    obtain ⟨ne,h⟩ := mem_erase.mp hs
    obtain ⟨p,q⟩ := mem_sdiff.mp h
    have hi := outside s p q ne
    generalize m s=t at *
    interval_cases t <;> decide
  have losing (s : κ) (hs : s∈A) : 2*(m s).choose 2+93*(58-m s) ≤ 3306 := by
    have low := keep s hs
    have high := hi s (sub hs)
    generalize m s=t at *
    interval_cases t <;> decide
  have ow := sum_le_sum weak
  have full := sum_le_sum losing
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,a28] at full ow
  change 2*(∑s∈A,(m s).choose 2)+93*D ≤ 28*3306 at full
  change 2*(∑s∈R,(m s).choose 2) ≤ 21*U at ow
  have sp := use (fun s => (m s).choose 2)
  change 2*(∑s∈K,(m s).choose 2)+25*D ≤ _
  omega

end FanStability
