import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capve135227f9f : Pack 267024384 2325823242187 :=
  packed_full [6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8] 24 _ _ (2^33) (by decide) (by decide) (by decide) (by decide)

theorem capv9c736e0134 : Pack 388836352 3710908524458 :=
  packed_full [10, 10, 10, 10, 10, 10, 10, 10, 10, 12] 42 _ _ (2^34) (by decide) (by decide) (by decide) (by decide)

theorem capv57f08931f8 : Pack 618164224 6939026367187 :=
  packed_full [8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10] 29 _ _ (2^34) (by decide) (by decide) (by decide) (by decide)

theorem capveb8ed95e76 : Pack 1075094528 14135132843220 :=
  packed_full [10, 10, 12, 12, 12, 12, 12, 12, 12, 12] 54 _ _ (2^36) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
