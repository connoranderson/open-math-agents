import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakv92aa3f45a1 : Pack 5307392 11253841252 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 6, 6] 18 14 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakv0aa17eb406 : Pack 5651456 12539994538 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 6, 6] 20 15 _ _ 19 (by decide) (by decide) (by decide) (by decide)

theorem capvfba08a9d75 : Pack 5959680 12968712300 :=
  packed_full [6, 6, 6, 6, 6, 6, 6, 6, 6, 6] 13 _ _ (2^26) (by decide) (by decide) (by decide) (by decide)

theorem capv4dd219aae3 : Pack 6121472 14095898437 :=
  packed_full [6, 8, 8, 8, 8, 8, 8, 8, 8] 20 _ _ (2^27) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
