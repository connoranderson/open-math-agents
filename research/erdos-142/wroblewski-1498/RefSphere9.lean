import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capv1b82568c1d : Pack 81773056 507689081325 :=
  packed_full [10, 10, 10, 12, 12, 12, 12, 12, 12] 45 _ _ (2^32) (by decide) (by decide) (by decide) (by decide)

theorem capva3870d6445 : Pack 136609792 998590847138 :=
  packed_full [4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6] 15 _ _ (2^31) (by decide) (by decide) (by decide) (by decide)

theorem capv6ebc8dedce : Pack 192757760 1508408559562 :=
  packed_full [8, 8, 8, 10, 10, 10, 10, 10, 10, 10] 36 _ _ (2^33) (by decide) (by decide) (by decide) (by decide)

theorem capv56f18f7cd1 : Pack 282006528 2420157733342 :=
  packed_full [8, 10, 10, 10, 10, 10, 10, 10, 10, 10] 36 _ _ (2^33) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
