import Fast

namespace Erdos142Centered
open Erdos142Nroot

theorem listed_free (A : List ℕ) (w mask mirror : ℕ)
    (hw : A.all (fun x => decide (x≤w))=true) (hm : covers A mask=true)
    (hr : A.all (fun x => mirror.testBit (2*w-x))=true)
    (hc : A.all (fun b => decide (mask &&& (mirror >>> (2*w-b-b)) = 2^b))=true) :
    ThreeAPFree (A.toFinset : Set ℕ) := by
  have small {x : ℕ} (hx : x∈A) : x≤w := of_decide_eq_true (List.all_eq_true.mp hw x hx)
  intro a ha b hb c hC eq
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have hc' := List.mem_toFinset.mp hC
  have wa := small ha'
  have wb := small hb'
  have wc := small hc'
  have rr : mirror.testBit (2*w-b-b+a)=true := by
    simpa only [show 2*w-b-b+a=2*w-c by omega] using List.all_eq_true.mp hr c hc'
  have test := congrArg (fun u : ℕ => u.testBit a) (of_decide_eq_true (List.all_eq_true.mp hc b hb'))
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow,
    List.all_eq_true.mp hm a ha',rr,Bool.and_self] at test
  exact (of_decide_eq_true test.symm).symm

theorem listed_card (A : List ℕ) (k : ℕ) (ha : A.length=k) (hc : A.IsChain (·<·)) :
    A.toFinset.card=k :=
  (List.toFinset_card_of_nodup (List.sortedLT_iff_isChain.mpr hc).nodup).trans ha

end Erdos142Centered
