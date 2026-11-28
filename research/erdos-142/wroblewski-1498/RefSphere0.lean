import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
theorem weakv3a7bce2eda : Pack 1416192 1607691607 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 8 12 _ _ 7 (by decide) (by decide) (by decide) (by decide)

def tabv9a07a5c686 : Array ℕ := #[6, 4, 3, 3, 4, 6, 13, 13, 13, 13, 13, 5, 3, 2, 2, 3, 5, 13, 13, 13, 13, 13, 4, 2, 1, 1, 2, 4, 13, 13, 13, 13, 13, 3, 1, 0, 0, 1, 3, 13, 13, 13, 13, 13, 3, 1, 0, 0, 1, 3, 13, 13, 13, 13, 13, 4, 2, 1, 1, 2, 4, 13, 13, 13, 13, 13, 5, 3, 2, 2, 3, 5, 13, 13, 13, 13, 13, 6, 4, 3, 3, 4, 6, 8]

theorem sparsev9a07a5c686 : Pack 1426048 1627178778 :=
  sparse_checked [6, 6, 6, 6, 6, 6, 6] 84 12 _ _ tabv9a07a5c686 (by decide) (by decide) (by decide) (by decide)

def tabvda44c40a9a : Array ℕ := #[8, 6, 4, 3, 3, 4, 6, 13, 13, 13, 13, 13, 5, 3, 2, 2, 3, 5, 13, 13, 13, 13, 13, 4, 2, 1, 1, 2, 4, 13, 13, 13, 13, 13, 3, 1, 0, 0, 1, 3, 13, 13, 13, 13, 13, 3, 1, 0, 0, 1, 3, 13, 13, 13, 13, 13, 4, 2, 1, 1, 2, 4, 13, 13, 13, 13, 13, 5, 3, 2, 2, 3, 5, 13, 13, 13, 13, 13, 6, 4, 3, 3, 4, 6, 8]

theorem sparsevda44c40a9a : Pack 1435904 1646665949 :=
  sparse_checked [6, 6, 6, 6, 6, 6, 6] 85 12 _ _ tabvda44c40a9a (by decide) (by decide) (by decide) (by decide)

theorem weakv3accd3d4e2 : Pack 2886656 4394357060 :=
  weak_checked [6, 6, 6, 6, 6, 6, 6, 6] 21 16 _ _ 20 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
