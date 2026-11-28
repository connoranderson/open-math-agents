import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem capvcee4742d0a : Pack 447000576 4324877929687 :=
  packed_full [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] 26 _ _ (2^34) (by decide) (by decide) (by decide) (by decide)

theorem capv57680bc718 : Pack 731949056 8789433398437 :=
  packed_full [8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10] 32 _ _ (2^34) (by decide) (by decide) (by decide) (by decide)

theorem capv4f659c8df4 : Pack 1255403520 17862732942187 :=
  packed_full [8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10] 36 _ _ (2^35) (by decide) (by decide) (by decide) (by decide)

theorem capv09e7186491 : Pack 2341699584 39336170443024 :=
  packed_full [12, 12, 12, 12, 12, 12, 14, 14, 14, 14] 65 _ _ (2^37) (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
