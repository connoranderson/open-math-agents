import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakve5a71a0b75 : Pack 8551936 21484606027 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 8] 17 15 _ _ 15 (by decide) (by decide) (by decide) (by decide)

theorem weakv74426967a2 : Pack 8900608 22786703362 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 8] 18 15 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakv00f83bcafd : Pack 10518528 30166865437 :=
  weak_checked [2, 6, 6, 6, 6, 6, 8, 8, 8] 19 18 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakva1635876b6 : Pack 10982400 31072777312 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 8, 8] 18 16 _ _ 17 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
