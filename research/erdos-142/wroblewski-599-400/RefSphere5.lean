import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakva0f08e02d4 : Pack 5859840 11935892237 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 6] 13 13 _ _ 11 (by decide) (by decide) (by decide) (by decide)

theorem weakvba7506795d : Pack 6204416 12890763616 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 6] 14 13 _ _ 13 (by decide) (by decide) (by decide) (by decide)

theorem weakvb2959e9535 : Pack 6777856 14800506374 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 6] 16 14 _ _ 15 (by decide) (by decide) (by decide) (by decide)

theorem weakvf979086773 : Pack 7286784 16710249132 :=
  weak_checked [4, 4, 6, 6, 6, 6, 6, 6, 6] 18 14 _ _ 17 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
