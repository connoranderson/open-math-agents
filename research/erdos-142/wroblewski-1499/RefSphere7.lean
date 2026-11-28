import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Refined
open Erdos142Nroot
theorem capve12ac6c784 : Pack 119425036288 6177053052487358 :=
  packed_full [10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12] 63 _ _ (2^43) (by decide) (by decide) (by decide) (by decide)

theorem capv7eb80179c4 : Pack 525539295232 39517681959189760 :=
  packed_full [12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 14, 14] 84 _ _ (2^45) (by decide) (by decide) (by decide) (by decide)

theorem capv9b98ce05d8 : Pack 3049174018048 346666176133506859 :=
  packed_full [20, 20, 20, 22, 22, 22, 22, 22, 22, 22, 22] 204 _ _ (2^49) (by decide) (by decide) (by decide) (by decide)

theorem capv1b9868f528 : Pack 26331743916032 4985998727179855612 :=
  packed_full [18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20] 186 _ _ (2^52) (by decide) (by decide) (by decide) (by decide)
end Erdos142Refined
