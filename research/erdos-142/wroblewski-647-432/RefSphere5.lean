import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakvf979086773 : Pack 7286784 16710249132 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 6] 18 14 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakve5a71a0b75 : Pack 8551936 21484606027 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 8] 17 15 _ _ 15 (by decide) (by decide) (by decide) (by decide)

theorem weakve376ca1509 : Pack 9202688 24088800697 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 8] 19 16 _ _ 18 (by decide) (by decide) (by decide) (by decide)

theorem weakv00f83bcafd : Pack 10518528 30166865437 :=
  weak_checked [2, 6, 6, 6, 6, 6, 8, 8, 8] 19 18 _ _ 17 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
