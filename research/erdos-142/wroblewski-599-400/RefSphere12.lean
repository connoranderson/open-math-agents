import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capv9c736e0134 : Pack 388836352 3710908524458 :=
  packed_full [10, 10, 10, 10, 10, 10, 10, 10, 10, 12] 42 _ _ (2^34) (by decide) (by decide) (by decide) (by decide)

theorem capv57f08931f8 : Pack 618164224 6939026367187 :=
  packed_full [8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10] 29 _ _ (2^34) (by decide) (by decide) (by decide) (by decide)

theorem capveb8ed95e76 : Pack 1075094528 14135132843220 :=
  packed_full [10, 10, 12, 12, 12, 12, 12, 12, 12, 12] 54 _ _ (2^36) (by decide) (by decide) (by decide) (by decide)

theorem capvb1de1bebcc : Pack 1836051456 28544354134924 :=
  packed_full [12, 12, 12, 12, 12, 12, 12, 12, 14, 14] 60 _ _ (2^37) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
