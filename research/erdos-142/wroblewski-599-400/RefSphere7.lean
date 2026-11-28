import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakv03a30764ae : Pack 11983872 33761523757 :=
  weak_checked [4, 6, 6, 6, 6, 6, 6, 6, 6] 23 17 _ _ 22 (by decide) (by decide) (by decide) (by decide)

theorem weakv3bb59ad07d : Pack 12435456 38263060258 :=
  weak_checked [2, 4, 6, 6, 6, 6, 6, 6, 6, 6] 9 13 _ _ 8 (by decide) (by decide) (by decide) (by decide)

theorem weakv70b4f2f929 : Pack 13132032 40244753812 :=
  weak_checked [2, 8, 8, 8, 10, 10, 10, 10] 31 30 _ _ 29 (by decide) (by decide) (by decide) (by decide)

theorem weakv826b8a8f42 : Pack 14387200 45583838437 :=
  weak_checked [2, 6, 6, 6, 6, 8, 8, 8, 8] 21 20 _ _ 19 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
