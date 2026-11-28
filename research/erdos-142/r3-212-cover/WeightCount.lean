import Cover

namespace Erdos142Hybrid

def weight (n mask : Nat) := (List.range n).countP mask.testBit

def weightCount (w : Nat) : Nat :=
  (shells.map fun l => (shells.map fun r =>
    if l ≤ r then centers.countP (fun z => z &&& cross l r == 0 &&
      (l != r || z ≤ reflect8 z) && weight 9 l + weight 9 r + weight 8 z == w)
    else 0).sum).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight_twelve : weightCount 12 = 32 := by decide +kernel

end Erdos142Hybrid
#print axioms Erdos142Hybrid.weight_twelve
