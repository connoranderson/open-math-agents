import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakvdf568a62d7 : Pack 6264320 14469224467 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 6, 8] 17 16 _ _ 16 (by decide) (by decide) (by decide) (by decide)

theorem capvf590112aec : Pack 6324096 15092813939 :=
  crop_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 8] 14 0 15092813939 _ _ (by decide) (by decide) (by decide) (by decide)

theorem weakv3583f5f404 : Pack 6511616 15346147162 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 6, 8] 18 16 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakv39d5051fae : Pack 6614016 16143349612 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 8, 8] 14 16 _ _ 13 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
