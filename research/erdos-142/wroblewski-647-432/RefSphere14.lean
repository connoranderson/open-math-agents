import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capvd5a6d68c17 : Pack 103178680393728 28550681404757148437 :=
  packed_full [16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18] 154 _ _ (2^54) (by decide) (by decide) (by decide) (by decide)

theorem capv1e2c48217c : Pack 1725641124093952 859132062141145392621 :=
  packed_full [22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22] 256 _ _ (2^58) (by decide) (by decide) (by decide) (by decide)

theorem capvf0f8398ab7 : Pack 51718605749551104 64162949396725463867187 :=
  packed_full [16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18] 193 _ _ (2^63) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
