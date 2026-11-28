import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capvf77963ee42 : Pack 5058395136 102945566047324 :=
  packed_full [14, 14, 14, 14, 14, 14, 14, 14, 14, 14] 80 _ _ (2^39) (by decide) (by decide) (by decide) (by decide)

theorem capvbcb9c60bf9 : Pack 12233705472 325108055394071 :=
  packed_full [10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12] 60 _ _ (2^39) (by decide) (by decide) (by decide) (by decide)

theorem capv473f99c60f : Pack 34835834880 1246785576215863 :=
  packed_full [12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14] 75 _ _ (2^41) (by decide) (by decide) (by decide) (by decide)

theorem capve12ac6c784 : Pack 119425036288 6177053052487358 :=
  packed_full [10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12] 63 _ _ (2^43) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
