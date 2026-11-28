import Modular

/-! Boolean witnesses for the integer seeds and modular digit tables. -/

namespace Erdos142Nroot
open Finset

def covers (A : List ℕ) (v : ℕ) := A.all (fun x => v.testBit x)

def ordinaryOK (A : List ℕ) (v : ℕ) :=
  A.all (fun a => A.all (fun b => decide (b≤a) || !(v.testBit (b+b-a))))

def modularOK (A : List ℕ) (v m : ℕ) :=
  A.all (fun a => A.all (fun b => decide (a=b) || !(v.testBit ((m+b+b-a) % m))))

theorem pack_list (A : List ℕ) (k w mask : ℕ) (hk : A.toFinset.card=k)
    (hw : A.all (fun a => decide (a≤w)) = true)
    (hm : covers A mask = true) (hc : ordinaryOK A mask = true) : Pack k w := by
  have hit {x : ℕ} (hx : x∈A) := List.all_eq_true.mp hm x hx
  have edge {x y : ℕ} (hx : x∈A) (hy : y∈A) (he : x<y) :
      mask.testBit (y+y-x) = false := by
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy
    simpa [Nat.not_le_of_lt he] using hh
  refine ⟨A.toFinset,hk,?_,?_⟩
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hw _ (List.mem_toFinset.mp hx))
  · intro x hx y hy z hz he
    have hX := List.mem_toFinset.mp hx
    have hY := List.mem_toFinset.mp hy
    have hZ := List.mem_toFinset.mp hz
    rcases lt_trichotomy x y with h|h|h
    · have e := edge hX hY h
      rw [show y+y-x=z by omega,hit hZ] at e
      contradiction
    · exact h
    · have e := edge hZ hY (by omega)
      rw [show y+y-z=x by omega,hit hX] at e
      contradiction

theorem modular_list (A : List ℕ) (m mask : ℕ)
    (hh : A.all (fun x => decide (x < m)) = true)
    (hm : covers A mask = true) (hc : modularOK A mask m = true) :
    Modular m A.toFinset := by
  intro a ha b hb c hc' he
  have hA := List.mem_toFinset.mp ha
  have hB := List.mem_toFinset.mp hb
  have hC := List.mem_toFinset.mp hc'
  have hlt {x} (hx : x∈A) : x < m := of_decide_eq_true (List.all_eq_true.mp hh x hx)
  by_contra hne
  have chk := List.all_eq_true.mp (List.all_eq_true.mp hc a hA) b hB
  have bad : mask.testBit ((m+b+b-a) % m) = false := by simpa [hne] using chk
  have he' : a+c ≡ b+b [MOD m] := he
  have add := he'.add_left (m-a)
  rw [show m-a+(a+c)=m+c by have := hlt hA; omega,
    show m-a+(b+b)=m+b+b-a by have := hlt hA; omega] at add
  change (m+c) % m=(m+b+b-a) % m at add
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (hlt hC)] at add
  rw [← add,List.all_eq_true.mp hm c hC] at bad
  contradiction

theorem digit_step {m k w u d s : ℕ} (D : List ℕ) (hm : 0 < m)
    (hd : D.toFinset.card=d) (hs : (D.filter fun x => decide (x≤u)).toFinset.card=s)
    (hD : D.all (fun x => decide (x < m)) = true) (hmod : Modular m D.toFinset)
    (hp : Pack (k+1) w) : Pack (k*d+s) (m*w+u) := by
  rw [← hd,← hs]
  apply product_truncated hm D.toFinset (D.filter fun x => decide (x≤u)).toFinset _ _ _ hmod hp
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hD x (List.mem_toFinset.mp hx))
  · intro x hx
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2

end Erdos142Nroot
#print axioms Erdos142Nroot.pack_list
#print axioms Erdos142Nroot.modular_list
#print axioms Erdos142Nroot.digit_step
