import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capv1b82568c1d : Pack 81773056 507689081325 :=
  packed_full [10, 10, 10, 12, 12, 12, 12, 12, 12] 45 _ _ (2^32) (by decide) (by decide) (by decide) (by decide)

theorem capv04a071c8ef : Pack 100222976 672639567187 :=
  packed_full [6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8] 20 _ _ (2^31) (by decide) (by decide) (by decide) (by decide)

theorem capvf6c1ada306 : Pack 134266880 940143839062 :=
  packed_full [8, 8, 8, 8, 8, 10, 10, 10, 10, 10] 32 _ _ (2^32) (by decide) (by decide) (by decide) (by decide)

theorem capv2ceba5b27c : Pack 181590528 1456895201593 :=
  packed_full [12, 12, 12, 12, 12, 12, 14, 14, 14] 59 _ _ (2^33) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
