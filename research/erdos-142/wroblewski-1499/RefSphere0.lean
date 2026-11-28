import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Refined
open Erdos142Nroot
theorem weakv3a7bce2eda : Pack 1416192 1607691607 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 8 12 _ _ 7 (by decide) (by decide) (by decide) (by decide)

theorem weakvfe69685aac : Pack 2947584 4608715941 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 22 16 _ _ 21 (by decide) (by decide) (by decide) (by decide)

theorem weakv92aa3f45a1 : Pack 5307392 11253841252 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 6, 6] 18 14 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem capv1fb4d20639 : Pack 5579520 12539994538 :=
  crop_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 6] 12 0 12539994538 _ _ (by decide) (by decide) (by decide) (by decide)
end Erdos142Refined
