import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capv8349b89bf7 : Pack 522919591936 37870914381835937 :=
  packed_full [16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18] 138 _ _ (2^46) (by decide) (by decide) (by decide) (by decide)

theorem capv9b98ce05d8 : Pack 3049174018048 346666176133506859 :=
  packed_full [20, 20, 20, 22, 22, 22, 22, 22, 22, 22, 22] 204 _ _ (2^49) (by decide) (by decide) (by decide) (by decide)

theorem capv1b9868f528 : Pack 26331743916032 4985998727179855612 :=
  packed_full [18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20] 186 _ _ (2^52) (by decide) (by decide) (by decide) (by decide)

theorem capve0751f8836 : Pack 351253712838656 126133521131075554687 :=
  packed_full [18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20] 192 _ _ (2^56) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
