import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakv525aa51424 : Pack 3132160 4823074822 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 8] 17 16 _ _ 16 (by decide) (by decide) (by decide) (by decide)

theorem weakv727fe9f253 : Pack 3255808 5115382387 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 8] 18 16 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakvdb2b12e62e : Pack 3595008 5992305082 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 8] 21 17 _ _ 20 (by decide) (by decide) (by decide) (by decide)

theorem weakv5de7b418d4 : Pack 3697152 6284612647 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 8] 22 17 _ _ 21 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
