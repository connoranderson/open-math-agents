import SphereTail
import PackedSphere
import Refinements

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Refined
open Erdos142Nroot
theorem capva102339d78 : Pack 11667584 38369674687 :=
  crop_pack [8, 8, 8, 8, 10, 10, 10, 8, 8] 25 0 38369674687 _ _ (by decide) (by decide) (by decide) (by decide)

theorem capv762121a141 : Pack 12829184 42883754062 :=
  crop_pack [8, 8, 8, 8, 10, 10, 10, 10, 10] 26 6597500625 49481254687 _ _ (by decide) (by decide) (by decide) (by decide)

theorem capv59a4f00f4f : Pack 14057472 48444505203 :=
  packed_full [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] 6 _ _ (2^27) (by decide) (by decide) (by decide) (by decide)

theorem capv122b8ba25a : Pack 14813696 54319421812 :=
  crop_pack [8, 8, 8, 10, 10, 10, 10, 10, 10] 26 8356834125 62676255937 _ _ (by decide) (by decide) (by decide) (by decide)
end Erdos142Refined
