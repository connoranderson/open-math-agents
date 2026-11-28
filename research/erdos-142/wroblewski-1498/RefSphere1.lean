import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakvfe69685aac : Pack 2947584 4608715941 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 22 16 _ _ 21 (by decide) (by decide) (by decide) (by decide)

theorem weakvc43f16198d : Pack 3004928 4823074822 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 23 16 _ _ 21 (by decide) (by decide) (by decide) (by decide)

theorem weakv727fe9f253 : Pack 3255808 5115382387 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 8] 18 16 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakve9e0f259c6 : Pack 5283328 11020429687 :=
  weak_checked [2, 8, 8, 8, 8, 8, 8, 8] 22 22 _ _ 21 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
