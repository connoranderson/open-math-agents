import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capv475c99058b : Pack 265887275008 16194268573410987 :=
  packed_full [16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18] 117 _ _ (2^45) (by decide) (by decide) (by decide) (by decide)

theorem capv16ed0c5888 : Pack 1378043678720 127846121209739887 :=
  packed_full [18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20] 171 _ _ (2^48) (by decide) (by decide) (by decide) (by decide)

theorem capv8fba4b568f : Pack 9938421977088 1496511939282226562 :=
  packed_full [16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18] 153 _ _ (2^50) (by decide) (by decide) (by decide) (by decide)

theorem capvd5a6d68c17 : Pack 103178680393728 28550681404757148437 :=
  packed_full [16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18] 154 _ _ (2^54) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
