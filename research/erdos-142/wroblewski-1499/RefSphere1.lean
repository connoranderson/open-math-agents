import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Refined
open Erdos142Nroot
theorem capvfba08a9d75 : Pack 5959680 12968712300 :=
  packed_full [6, 6, 6, 6, 6, 6, 6, 6, 6, 6] 13 _ _ (2^26) (by decide) (by decide) (by decide) (by decide)

theorem capv4dd219aae3 : Pack 6121472 14095898437 :=
  packed_full [6, 8, 8, 8, 8, 8, 8, 8, 8] 20 _ _ (2^27) (by decide) (by decide) (by decide) (by decide)

theorem capvf590112aec : Pack 6324096 15092813939 :=
  crop_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 8] 14 0 15092813939 _ _ (by decide) (by decide) (by decide) (by decide)

theorem capv75b85739ba : Pack 6429696 15326659991 :=
  crop_pack [6, 6, 6, 6, 6, 6, 6, 6, 6, 8] 13 0 15326659991 _ _ (by decide) (by decide) (by decide) (by decide)
end Erdos142Refined
