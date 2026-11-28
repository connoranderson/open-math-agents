import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capvbd5e0d86dd : Pack 67169169408 2779530283277761 :=
  packed_full [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14] 86 _ _ (2^42) (by decide) (by decide) (by decide) (by decide)

theorem capv475c99058b : Pack 265887275008 16194268573410987 :=
  packed_full [16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18] 117 _ _ (2^45) (by decide) (by decide) (by decide) (by decide)

theorem capv16ed0c5888 : Pack 1378043678720 127846121209739887 :=
  packed_full [18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20] 171 _ _ (2^48) (by decide) (by decide) (by decide) (by decide)

theorem capv8fba4b568f : Pack 9938421977088 1496511939282226562 :=
  packed_full [16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18] 153 _ _ (2^50) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
