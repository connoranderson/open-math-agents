import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Refined
open Erdos142Nroot
theorem capv0decf829b9 : Pack 46172160 211438476562 :=
  packed_full [6, 8, 8, 8, 8, 8, 8, 8, 8, 8] 23 _ _ (2^30) (by decide) (by decide) (by decide) (by decide)

theorem capv9f2d2b61e5 : Pack 58752000 288325195312 :=
  packed_full [8, 8, 8, 8, 8, 8, 8, 8, 8, 8] 26 _ _ (2^31) (by decide) (by decide) (by decide) (by decide)

theorem capvc13acd82f1 : Pack 70687744 419395328051 :=
  packed_full [10, 10, 10, 10, 12, 12, 12, 12, 12] 44 _ _ (2^32) (by decide) (by decide) (by decide) (by decide)

theorem capv1b82568c1d : Pack 81773056 507689081325 :=
  packed_full [10, 10, 10, 12, 12, 12, 12, 12, 12] 45 _ _ (2^32) (by decide) (by decide) (by decide) (by decide)
end Erdos142Refined
