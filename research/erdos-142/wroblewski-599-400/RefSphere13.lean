import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capv1b97f1df8c : Pack 3732156416 70507261964711 :=
  packed_full [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12] 45 _ _ (2^37) (by decide) (by decide) (by decide) (by decide)

theorem capv2f2cfe6818 : Pack 8375777280 205398512593978 :=
  packed_full [14, 14, 14, 14, 14, 16, 16, 16, 16, 16] 89 _ _ (2^40) (by decide) (by decide) (by decide) (by decide)

theorem capvafb6f00549 : Pack 21159268352 656520145103263 :=
  packed_full [12, 12, 12, 12, 12, 12, 12, 12, 12, 14, 14] 66 _ _ (2^40) (by decide) (by decide) (by decide) (by decide)

theorem capvbd5e0d86dd : Pack 67169169408 2779530283277761 :=
  packed_full [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14] 86 _ _ (2^42) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
