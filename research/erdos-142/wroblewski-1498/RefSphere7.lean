import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capv1705e98e58 : Pack 17927168 70479492187 :=
  crop_pack [6, 8, 8, 8, 8, 8, 8, 8, 8, 8] 20 56383593750 126863085937 _ _ (by decide) (by decide) (by decide) (by decide)

theorem capv883429290a : Pack 21863424 83385070312 :=
  packed_full [6, 6, 6, 6, 8, 8, 8, 8, 8, 8] 20 _ _ (2^29) (by decide) (by decide) (by decide) (by decide)

theorem capvfaba64515f : Pack 24840704 100560570637 :=
  packed_full [8, 8, 10, 10, 10, 10, 10, 10, 10] 32 _ _ (2^30) (by decide) (by decide) (by decide) (by decide)

theorem capve15d5733b6 : Pack 30052352 127376722807 :=
  packed_full [8, 10, 10, 10, 10, 10, 10, 10, 10] 33 _ _ (2^30) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
