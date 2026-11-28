import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakvcf9ffce907 : Pack 3872256 6576920212 :=
  weak_checked [6, 6, 6, 6, 6, 6, 8, 8] 17 17 _ _ 16 (by decide) (by decide) (by decide) (by decide)

theorem weakv7f6900995c : Pack 4373504 7772723887 :=
  weak_checked [6, 6, 6, 6, 6, 6, 8, 8] 20 17 _ _ 19 (by decide) (by decide) (by decide) (by decide)

theorem weakv18f0d0038f : Pack 5146112 10026149479 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 6] 11 13 _ _ 10 (by decide) (by decide) (by decide) (by decide)

theorem weakvb103e0725f : Pack 5515264 10981020858 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 6] 12 13 _ _ 11 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
