import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Refined
open Erdos142Nroot
theorem capve0751f8836 : Pack 351253712838656 126133521131075554687 :=
  packed_full [18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20] 192 _ _ (2^56) (by decide) (by decide) (by decide) (by decide)

theorem capv41afb44d0d : Pack 8071077175525376 6107848440795323125312 :=
  packed_full [18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20] 213 _ _ (2^60) (by decide) (by decide) (by decide) (by decide)
end Erdos142Refined
