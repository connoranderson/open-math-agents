import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakva4d7782719 : Pack 14064640 47266133260 :=
  weak_checked [2, 4, 4, 6, 6, 6, 6, 6, 6, 6] 17 14 _ _ 15 (by decide) (by decide) (by decide) (by decide)

theorem weakva74ed6f9d4 : Pack 14989312 52995361534 :=
  weak_checked [2, 4, 4, 6, 6, 6, 6, 6, 6, 6] 19 15 _ _ 18 (by decide) (by decide) (by decide) (by decide)

theorem capv145fc04130 : Pack 16521216 57769718429 :=
  packed_full [4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6] 13 _ _ (2^28) (by decide) (by decide) (by decide) (by decide)

theorem weakv6651d2ab8f : Pack 17494016 69954514987 :=
  weak_checked [2, 2, 6, 6, 6, 6, 6, 6, 8, 8] 20 17 _ _ 19 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
