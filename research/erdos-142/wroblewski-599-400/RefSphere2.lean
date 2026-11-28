import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakva5cf2e7ff8 : Pack 2364928 3108203774 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 15 14 _ _ 13 (by decide) (by decide) (by decide) (by decide)

theorem weakvb938000ea6 : Pack 2481664 3322562655 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 16 14 _ _ 15 (by decide) (by decide) (by decide) (by decide)

theorem weakva5af20f8e3 : Pack 2653696 3751280417 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 18 14 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakv8e4df1b4eb : Pack 2980352 4356914062 :=
  weak_checked [8, 8, 8, 8, 8, 8, 8] 26 23 _ _ 25 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
