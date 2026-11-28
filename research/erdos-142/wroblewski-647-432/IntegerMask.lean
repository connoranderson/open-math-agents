import Fast

namespace Erdos142Nroot
/-- Reflecting the bit set about each occupied midpoint checks every ordinary
progression using one bitwise intersection per point. -/
theorem integer_mask (A : List ℕ) (k w mask mirror : ℕ)
    (hlen : A.length=k) (hinc : A.IsChain (· < ·))
    (hw : A.all (fun x => decide (x≤w)) = true)
    (hm : covers A mask = true)
    (hr : A.all (fun x => mirror.testBit (2*w-x)) = true)
    (hc : A.all (fun b => decide (mask &&& (mirror >>> (2*w-b-b)) = 2^b)) = true) :
    Pack k w := by
  have nd : A.Nodup := (List.sortedLT_iff_isChain.mpr hinc).nodup
  have small {x : ℕ} (hx : x∈A) : x≤w := of_decide_eq_true (List.all_eq_true.mp hw x hx)
  refine ⟨A.toFinset,(List.toFinset_card_of_nodup nd).trans hlen,?_,?_⟩
  · intro x hx
    exact small (List.mem_toFinset.mp hx)
  · intro a ha b hb c hC eq
    have ha' := List.mem_toFinset.mp ha
    have hb' := List.mem_toFinset.mp hb
    have hc' := List.mem_toFinset.mp hC
    have smalla := small ha'
    have smallb := small hb'
    have smallc := small hc'
    have reflected : mirror.testBit (2*w-b-b+a)=true := by
      simpa only [show 2*w-b-b+a=2*w-c by omega] using List.all_eq_true.mp hr c hc'
    have test := congrArg (fun u : ℕ => u.testBit a) (of_decide_eq_true (List.all_eq_true.mp hc b hb'))
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow,
      List.all_eq_true.mp hm a ha',reflected,Bool.and_self] at test
    exact (of_decide_eq_true test.symm).symm
end Erdos142Nroot
#print axioms Erdos142Nroot.integer_mask
