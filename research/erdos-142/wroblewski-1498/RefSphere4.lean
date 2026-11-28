import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakv5b78c10739 : Pack 8423936 22122367987 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 8, 8] 19 17 _ _ 17 (by decide) (by decide) (by decide) (by decide)

theorem weakv79845664be : Pack 8747008 23318171662 :=
  weak_checked [2, 6, 6, 6, 6, 6, 6, 8, 8] 20 17 _ _ 19 (by decide) (by decide) (by decide) (by decide)

theorem weakv0b3708c140 : Pack 10927104 31797506812 :=
  weak_checked [2, 6, 6, 6, 6, 6, 8, 8, 8] 20 18 _ _ 19 (by decide) (by decide) (by decide) (by decide)

theorem weakv3a06d54b2c : Pack 11719680 35807676712 :=
  weak_checked [2, 4, 4, 6, 6, 6, 6, 6, 6, 6] 13 13 _ _ 11 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
