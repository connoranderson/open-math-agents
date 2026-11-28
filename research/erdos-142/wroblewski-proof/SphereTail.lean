import Sphere
import Tail

namespace Erdos142Nroot
open Erdos142Sphere

private theorem even_digits {qs : List ℕ} (he : qs.all (fun q => decide (Even q)) = true) :
    ∀ q ∈ qs, Even q := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp he q hq)

theorem full_pack (qs : List ℕ) (e k w : ℕ)
    (he : qs.all (fun q => decide (Even q)) = true)
    (hk : (row qs e)[e] = k) (hw : (radix qs-1)/2 ≤ w) : Pack k w := by
  obtain ⟨A, hc, hbound, hfree⟩ := full_witness qs e (even_digits he)
  exact ⟨A,hc.trans hk,fun x hx => (hbound x hx).trans hw,hfree⟩

theorem crop_pack (qs : List ℕ) (e lo hi k w : ℕ)
    (he : qs.all (fun q => decide (Even q)) = true) (hle : lo≤hi+1)
    (hk : k ≤ cap qs e (hi+1)-cap qs e lo) (hw : hi-lo ≤ w) : Pack k w := by
  obtain ⟨A,hc,hbound,hfree⟩ := crop_witness qs e lo hi hle (even_digits he)
  apply pack_shrink (n:=k) (k:=cap qs e (hi+1)-cap qs e lo) _ hk
  exact ⟨A,hc,fun x hx => (hbound x hx).trans hw,hfree⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sphere_digits : Pack 344186880 3065533128900 := by
  exact full_pack (List.replicate 10 10) 39 _ _ (by decide) (by decide) (by decide)

theorem root_of_row {a b w n : ℕ} (hp : Pack b w) (hnum : (w+1)^2 ≤ a^3)
    (lo : a≤n) (hi : n≤b) : RootBound n :=
  ⟨w,pack_shrink hp hi,hnum.trans (Nat.pow_le_pow_left lo 3)⟩

end Erdos142Nroot
#print axioms Erdos142Nroot.sphere_digits
