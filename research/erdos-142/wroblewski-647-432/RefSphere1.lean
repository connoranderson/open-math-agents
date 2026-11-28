import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakvad782bcd18 : Pack 1861120 2250768250 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 11 13 _ _ 10 (by decide) (by decide) (by decide) (by decide)

theorem weakv6c2bfc0581 : Pack 2126336 2679486012 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 13 14 _ _ 12 (by decide) (by decide) (by decide) (by decide)

theorem weakv8320dcc9ad : Pack 2248192 2893844893 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 14 14 _ _ 13 (by decide) (by decide) (by decide) (by decide)

theorem weakva5cf2e7ff8 : Pack 2364928 3108203774 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 15 14 _ _ 13 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
