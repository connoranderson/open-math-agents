import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakv826b8a8f42 : Pack 14387200 45583838437 :=
  weak_checked [2, 6, 6, 6, 6, 8, 8, 8, 8] 21 20 _ _ 19 (by decide) (by decide) (by decide) (by decide)

theorem weakv11410099d8 : Pack 15822848 51767669761 :=
  weak_checked [2, 4, 6, 6, 6, 6, 6, 6, 6, 6] 12 13 _ _ 11 (by decide) (by decide) (by decide) (by decide)

theorem weakva44236f481 : Pack 16883712 56269206262 :=
  weak_checked [2, 4, 6, 6, 6, 6, 6, 6, 6, 6] 13 14 _ _ 12 (by decide) (by decide) (by decide) (by decide)

theorem weakv6f4df2d711 : Pack 18776064 65272279264 :=
  weak_checked [2, 4, 6, 6, 6, 6, 6, 6, 6, 6] 15 15 _ _ 14 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
