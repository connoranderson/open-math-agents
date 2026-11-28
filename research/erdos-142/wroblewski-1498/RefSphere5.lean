import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakv3bb59ad07d : Pack 12435456 38263060258 :=
  weak_checked [2, 4, 6, 6, 6, 6, 6, 6, 6, 6] 9 13 _ _ 8 (by decide) (by decide) (by decide) (by decide)

theorem weakv3e84cd8ae8 : Pack 12494848 42287695312 :=
  weak_checked [2, 2, 8, 8, 8, 8, 8, 8, 8] 28 23 _ _ 27 (by decide) (by decide) (by decide) (by decide)

theorem capv762121a141 : Pack 12829184 42883754062 :=
  crop_pack [8, 8, 8, 8, 10, 10, 10, 10, 10] 26 6597500625 49481254687 _ _ (by decide) (by decide) (by decide) (by decide)

theorem weakv4f7da67678 : Pack 13555712 44401519123 :=
  weak_checked [2, 4, 4, 6, 6, 6, 6, 6, 6, 6] 16 14 _ _ 15 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
