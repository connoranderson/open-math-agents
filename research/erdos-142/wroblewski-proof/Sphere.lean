import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos142Sphere
open Finset

/-- Radix product of a list of alphabet sizes. Inside the recursion the most
significant coordinate is listed first. -/
def radix : List ℕ → ℕ
  | [] => 1
  | q :: qs => (2*q-1)*radix qs

def charge (q x : ℕ) : ℕ :=
  let h := q/2
  let j := if x<h then h-1-x else x-h
  j*(j+1)/2

private lemma twice_tri (j : ℕ) : 2*(j*(j+1)/2) = j*(j+1) := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self j
  omega

private lemma charge_square {q : ℕ} (hq : Even q) (x : ℕ) :
    8*(charge q x : ℤ)+1 = (2*(x:ℤ)-((q:ℤ)-1))^2 := by
  obtain ⟨h,rfl⟩ := hq
  have hh : (h+h)/2 = h := by omega
  by_cases hx : x<h
  · have hj : ((h-1-x : ℕ):ℤ) = (h:ℤ)-1-x := by omega
    have ht := congrArg (fun n : ℕ => (n:ℤ)) (twice_tri (h-1-x))
    simp only [charge,hh,if_pos hx]
    push_cast at ht ⊢
    rw [hj] at ht ⊢
    nlinarith
  · have hj : ((x-h : ℕ):ℤ) = (x:ℤ)-h := by omega
    have ht := congrArg (fun n : ℕ => (n:ℤ)) (twice_tri (x-h))
    simp only [charge,hh,if_neg hx]
    push_cast at ht ⊢
    rw [hj] at ht ⊢
    nlinarith

private lemma charge_midpoint {q x y z : ℕ} (hq : Even q) (h : x+z=y+y) :
    2*charge q y ≤ charge q x+charge q z ∧
    (2*charge q y = charge q x+charge q z → x=z) := by
  have hx := charge_square hq x
  have hy := charge_square hq y
  have hz := charge_square hq z
  have hm : (x:ℤ)+z=y+y := by exact_mod_cast h
  have iden : 16 * ((charge q x:ℤ) + charge q z - 2*charge q y) = (2*(x:ℤ)-2*z)^2 := by
    linear_combination 2*hx + 2*hz - 4*hy + (4*(x:ℤ)+8*y+4*z-8*q+8)*hm
  constructor
  · have h' : 2*(charge q y:ℤ) ≤ charge q x+charge q z := by nlinarith [sq_nonneg (2*(x:ℤ)-2*z)]
    exact_mod_cast h'
  · intro he
    have he' : (2:ℤ)*charge q y = charge q x+charge q z := by exact_mod_cast he
    have hs : (2*(x:ℤ)-2*z)^2=0 := by linarith
    have hxz : (x:ℤ)=z := by nlinarith
    exact_mod_cast hxz

/-- Points of a fixed total digit charge, before cropping to a given length. -/
def layer : List ℕ → ℕ → Finset ℕ
  | [], e => if e=0 then {0} else ∅
  | q::qs, e => (range q).biUnion fun x =>
      if charge q x ≤ e then (layer qs (e-charge q x)).image (fun y => x*radix qs+y) else ∅

private lemma split_layer {q e t : ℕ} {qs : List ℕ} : t ∈ layer (q::qs) e ↔
    ∃ x<q, ∃ y∈layer qs (e-charge q x), charge q x ≤ e ∧ x*radix qs+y=t := by
  simp only [layer,mem_biUnion,mem_range]
  constructor
  · rintro ⟨x,hx,ht⟩
    split_ifs at ht with hc
    · obtain ⟨y,hy,he⟩ := mem_image.mp ht
      exact ⟨x,hx,y,hy,hc,he⟩
    · simp at ht
  · rintro ⟨x,hx,y,hy,hc,rfl⟩
    exact ⟨x,hx,by simp only [if_pos hc]; exact mem_image.mpr ⟨y,hy,rfl⟩⟩

private lemma zero_layer {e t : ℕ} (ht : t ∈ layer [] e) : t=0 ∧ e=0 := by
  by_cases h : e=0 <;> simp_all [layer]

private theorem twice_lt_radix {qs : List ℕ} {e t : ℕ} (ht : t ∈ layer qs e) :
    2*t<radix qs := by
  induction qs generalizing e t with
  | nil => obtain ⟨rfl,rfl⟩ := zero_layer ht; decide
  | cons q qs ih =>
    obtain ⟨x,hx,y,hy,_,rfl⟩ := split_layer.mp ht
    have hb := ih hy
    have hi : 2*x+1≤2*q-1 := by omega
    calc 2*(x*radix qs+y) < (2*x+1)*radix qs := by nlinarith
         _ ≤ radix (q::qs) := Nat.mul_le_mul_right _ hi

private lemma separate_digits {x y a b r : ℕ} (ha : a<r) (hb : b<r) (he : x*r+a=y*r+b) :
    x=y ∧ a=b := by
  have hmod := congrArg (·%r) he
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hmod
  have hr : 0<r := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hr (by omega),hmod⟩

private theorem midpoint_layers (qs : List ℕ) (hq : ∀ q∈qs, Even q) {a b c i j k : ℕ}
    (ha : a ∈ layer qs i) (hb : b ∈ layer qs j) (hc : c ∈ layer qs k) (hm : a+c=b+b) :
    2 * j ≤ i + k ∧ (2 * j = i + k → a = c) := by
  induction qs generalizing a b c i j k with
  | nil => obtain ⟨rfl,rfl⟩ := zero_layer ha; obtain ⟨rfl,rfl⟩ := zero_layer hb
           obtain ⟨rfl,rfl⟩ := zero_layer hc; decide
  | cons q qs ih =>
    obtain ⟨x,_,u,hu,hi,rfl⟩ := split_layer.mp ha
    obtain ⟨y,_,v,hv,hj,rfl⟩ := split_layer.mp hb
    obtain ⟨z,_,w,hw,hk,rfl⟩ := split_layer.mp hc
    have hhi := twice_lt_radix hu
    have hhj := twice_lt_radix hv
    have hhk := twice_lt_radix hw
    have sep := separate_digits (x:=x+z) (y:=y+y) (a:=u+w) (b:=v+v) (r:=radix qs)
       (by omega) (by omega) (by simpa only [add_mul] using (show (x*radix qs + z*radix qs) + (u+w) = (y*radix qs+y*radix qs)+(v+v) by omega))
    obtain ⟨h₁,h₂⟩ := charge_midpoint (hq q (by simp)) sep.1
    obtain ⟨h₃,h₄⟩ := ih (fun q' hq' => hq q' (by simp [hq'])) hu hv hw sep.2
    refine ⟨by omega,fun he => ?_⟩
    have eqhead := h₂ (by omega)
    have eqtail := h₄ (by omega)
    rw [eqhead,eqtail]

private theorem layer_threeAPFree (qs : List ℕ) (hq : ∀ q∈qs, Even q) (e : ℕ) :
    ThreeAPFree (layer qs e : Set ℕ) := by
  apply threeAPFree_iff_eq_right.mpr
  intro a ha b hb c hc h
  exact (midpoint_layers qs hq ha hb hc h).2 (by omega)

end Erdos142Sphere
namespace Erdos142Sphere
open Finset

def truncated (qs : List ℕ) (e L : ℕ) := (layer qs e).filter (· < L)

private def block (q : ℕ) (qs : List ℕ) (e L x : ℕ) : Finset ℕ :=
  if charge q x ≤ e then (truncated qs (e-charge q x) (L-x*radix qs)).image (fun y => x*radix qs+y) else ∅

private lemma mem_block {q e L x t : ℕ} {qs : List ℕ} :
    t ∈ block q qs e L x ↔ ∃ y∈layer qs (e-charge q x),
      charge q x ≤ e ∧ x*radix qs+y=t ∧ t<L := by
  unfold block
  split_ifs with h
  · constructor
    · intro hmem
      obtain ⟨y,hy,hey⟩ := mem_image.mp hmem
      subst t
      obtain ⟨hm,hbound⟩ := mem_filter.mp (show y ∈ truncated qs (e-charge q x) (L-x*radix qs) from hy)
      exact ⟨y,hm,h,rfl,by omega⟩
    · rintro ⟨y,hm,_,rfl,hbound⟩
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hm,by omega⟩,rfl⟩
  · simp [h]

private lemma cons_card (q : ℕ) (qs : List ℕ) (e L : ℕ) :
    (truncated (q::qs) e L).card = ∑ x ∈ range q,
        if charge q x ≤ e then (truncated qs (e-charge q x) (L-x*radix qs)).card else 0 := by
  have parts : truncated (q::qs) e L = (range q).biUnion (block q qs e L) := by
    ext t
    simp only [truncated,mem_filter,split_layer,mem_biUnion,mem_range,mem_block]
    aesop
  have dis : ((range q : Finset ℕ) : Set ℕ).PairwiseDisjoint (block q qs e L) := by
    intro x hx z hz hne
    apply Finset.disjoint_left.mpr
    intro t htx htz
    obtain ⟨u,hu,_,eu,_⟩ := mem_block.mp htx
    obtain ⟨v,hv,_,ev,_⟩ := mem_block.mp htz
    have h₁ := twice_lt_radix hu
    have h₂ := twice_lt_radix hv
    exact hne (separate_digits (by omega) (by omega) (eu.trans ev.symm)).1
  rw [parts,card_biUnion dis]
  apply sum_congr rfl
  intro x hx
  by_cases h : charge q x ≤ e
  · simp only [block,if_pos h]
    apply card_image_of_injective
    intro y z he
    exact Nat.add_left_cancel he
  · simp [block,h]

private lemma truncated_full (qs : List ℕ) (e L : ℕ) (h : radix qs ≤ L) :
    truncated qs e L = layer qs e := by
  apply filter_eq_self.mpr
  intro y hy
  have := twice_lt_radix hy
  omega

private lemma full_cons (q : ℕ) (qs : List ℕ) (e : ℕ) :
    (layer (q::qs) e).card = ∑ x ∈ range q,
      if charge q x ≤ e then (layer qs (e-charge q x)).card else 0 := by
  rw [← truncated_full (q::qs) e _ (le_refl _), cons_card]
  apply sum_congr rfl
  intro x hx
  have hx' := mem_range.mp hx
  have h : (x+1)*radix qs ≤ (2*q-1)*radix qs := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul,one_mul] at h
  have h' : radix qs ≤ radix (q::qs) - x*radix qs := by dsimp [radix]; omega
  rw [truncated_full _ _ _ h']

/-- Dynamic programming table of the sizes of the complete energy layers. -/
def row : (qs : List ℕ) → (E : ℕ) → Vector ℕ (E+1)
  | [], E => Vector.ofFn fun d : Fin (E+1) => if d.val=0 then 1 else 0
  | q::qs, E =>
      let previous := row qs E
      Vector.ofFn fun d : Fin (E+1) => ∑ x ∈ range q,
        if charge q x ≤ d.val then previous[d.val-charge q x]'(by omega) else 0

private lemma row_spec (qs : List ℕ) (E e : ℕ) (h : e<E+1) :
    (row qs E)[e] = (layer qs e).card := by
  induction qs generalizing e with
  | nil => by_cases he : e=0 <;> simp [row,layer,he]
  | cons q qs ih =>
    simp only [row, Vector.getElem_ofFn,full_cons]
    apply sum_congr rfl
    intro x hx
    by_cases he : charge q x ≤ e
    · simp only [if_pos he]
      apply ih
    · simp [he]

def clipped : List ℕ → ℕ → ℕ → ℕ
  | [], e, L => if e=0 ∧ 0<L then 1 else 0
  | q::qs, e, L =>
      if L=0 then 0
      else if radix (q::qs) ≤ L then (row (q::qs) e)[e]
      else ∑ x ∈ range q, if charge q x ≤ e then clipped qs (e-charge q x) (L-x*radix qs) else 0

private lemma clipped_spec (qs : List ℕ) (e L : ℕ) : clipped qs e L = (truncated qs e L).card := by
  induction qs generalizing e L with
  | nil => by_cases he : e=0 <;> by_cases hL : 0<L <;> simp [clipped,truncated,layer,he,hL,filter_singleton]
  | cons q qs ih =>
    by_cases hzero : L=0
    · simp [clipped,hzero,truncated]
    by_cases hfull : radix (q::qs) ≤ L
    · simp [clipped,hzero,hfull,truncated_full _ _ _ hfull,row_spec]
    · rw [clipped,if_neg hzero,if_neg hfull,cons_card]
      apply sum_congr rfl
      intro x hx
      by_cases h : charge q x ≤ e <;> simp [h,ih]

/-- Capacity of a fixed energy sphere on [0,L), given alphabet sizes from
least significant to most significant. -/
def cap (qs : List ℕ) (e L : ℕ) := clipped qs.reverse e L

theorem cap_witness (qs : List ℕ) (e L : ℕ) (h : ∀ q∈qs, 0<q ∧ Even q) :
    ∃ B : Finset ℕ, B.card = cap qs e L ∧ (∀ x ∈ B, x < L) ∧ ThreeAPFree (B : Set ℕ) := by
  let B := truncated qs.reverse e L
  have hfree := layer_threeAPFree qs.reverse (fun q hq => (h q (by simpa using hq)).2) e
  exact ⟨B, (clipped_spec qs.reverse e L).symm, fun x hx => (mem_filter.mp hx).2,
    hfree.mono (show (B : Set ℕ) ⊆ layer qs.reverse e from filter_subset _ _)⟩

theorem cap_le_roth (qs : List ℕ) (e L : ℕ) (h : ∀ q∈qs, 0<q ∧ Even q) :
    cap qs e L ≤ rothNumberNat L := by
  obtain ⟨B,hcard,hbound,hfree⟩ := cap_witness qs e L h
  exact hfree.le_rothNumberNat B hbound hcard

end Erdos142Sphere
#print axioms Erdos142Sphere.cap_le_roth
namespace Erdos142Sphere

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cap_six_ten : cap (List.replicate 10 6) 13 12968712301 = 5959680 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cap_six_nine_eight : cap (List.replicate 9 6 ++ [8]) 14 15092813940 = 6324096 := by decide

theorem roth_six_ten : 5959680 ≤ rothNumberNat 12968712301 := by
  rw [← cap_six_ten]
  apply cap_le_roth
  intro q hq
  have h : q=6 := List.eq_of_mem_replicate hq
  subst q
  decide

theorem roth_six_nine_eight : 6324096 ≤ rothNumberNat 15092813940 := by
  rw [← cap_six_nine_eight]
  apply cap_le_roth
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · have he : q=6 := List.eq_of_mem_replicate h
    subst q
    decide
  · simp only [List.mem_singleton] at h
    subst q
    decide

end Erdos142Sphere
#print axioms Erdos142Sphere.cap_six_ten
#print axioms Erdos142Sphere.cap_six_nine_eight
#print axioms Erdos142Sphere.roth_six_ten
#print axioms Erdos142Sphere.roth_six_nine_eight
namespace Erdos142Sphere
open Finset

theorem full_witness (qs : List ℕ) (e : ℕ) (h : ∀ q∈qs, Even q) :
    ∃ A : Finset ℕ, A.card = (row qs e)[e] ∧
      (∀ x∈A, x ≤ (radix qs-1)/2) ∧ ThreeAPFree (A : Set ℕ) := by
  refine ⟨layer qs e,(row_spec qs e e (by omega)).symm,?_,layer_threeAPFree qs h e⟩
  intro x hx
  have h := twice_lt_radix hx
  omega

theorem crop_witness (qs : List ℕ) (e lo hi : ℕ) (hle : lo≤hi+1) (h : ∀ q∈qs, Even q) :
    ∃ W : Finset ℕ, W.card = cap qs e (hi+1) - cap qs e lo ∧
      (∀ x∈W, x≤hi-lo) ∧ ThreeAPFree (W:Set ℕ) := by
  let U := truncated qs.reverse e (hi+1)
  let D := truncated qs.reverse e lo
  have sub : D ⊆ U := by intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 hle⟩
  let B := U \ D
  have bounds {x : ℕ} (hx : x∈B) : x∈layer qs.reverse e ∧ lo≤x ∧ x≤hi := by
    obtain ⟨hup,hout⟩ := mem_sdiff.mp hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hup
    refine ⟨hm,?_,by omega⟩
    by_contra! bad
    exact hout (mem_filter.mpr ⟨hm,bad⟩)
  have cinj : Set.InjOn (fun x : ℕ => x-lo) B := by
    intro x hx y hy he
    have hx' := (bounds hx).2.1
    have hy' := (bounds hy).2.1
    change x-lo=y-lo at he
    omega
  refine ⟨B.image (fun x => x-lo),?_,?_,?_⟩
  · rw [card_image_of_injOn cinj]
    change (U \ D).card = _
    rw [card_sdiff_of_subset sub]
    simp only [U,D,cap,clipped_spec]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have h := (bounds hy).2
    omega
  · apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    have ha' := bounds ha
    have hb' := bounds hb
    have hc' := bounds hc
    have hi := midpoint_layers qs.reverse (fun q hq => h q (by simpa using hq)) ha'.1 hb'.1 hc'.1 (by omega)
    rw [hi.2 (by omega)]

end Erdos142Sphere
#print axioms Erdos142Sphere.full_witness
#print axioms Erdos142Sphere.crop_witness
