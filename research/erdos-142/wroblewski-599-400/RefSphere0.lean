import SphereTail
import PackedSphere
import Refinements
import SparseCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
def tabv832aa64c67 : Array ℕ := #[6, 5, 5, 6, 13, 13, 13, 5, 4, 4, 5, 13, 13, 13, 4, 3, 3, 4, 13, 13, 13, 3, 2, 2, 3, 13, 13, 13, 2, 1, 1, 2, 13, 13, 13, 1, 0, 0, 1, 13, 13, 13, 1, 0, 0, 1, 13, 13, 13, 2, 1, 1, 2, 13, 13, 13, 3, 2, 2, 3, 13, 13, 13, 4, 3, 3, 4, 13, 13, 13, 5, 4, 4, 5, 13, 13, 13, 6, 5, 5, 6, 7, 8]

theorem sparsev832aa64c67 : Pack 1421184 1607691607 :=
  sparse_checked [6, 6, 6, 6, 6, 6, 6] 83 12 _ _ tabv832aa64c67 (by decide) (by decide) (by decide) (by decide)

def tabvb85e9628d7 : Array ℕ := #[7, 6, 5, 5, 6, 13, 13, 13, 5, 4, 4, 5, 13, 13, 13, 4, 3, 3, 4, 13, 13, 13, 3, 2, 2, 3, 13, 13, 13, 2, 1, 1, 2, 13, 13, 13, 1, 0, 0, 1, 13, 13, 13, 1, 0, 0, 1, 13, 13, 13, 2, 1, 1, 2, 13, 13, 13, 3, 2, 2, 3, 13, 13, 13, 4, 3, 3, 4, 13, 13, 13, 5, 4, 4, 5, 13, 13, 13, 6, 5, 5, 6, 7, 8]

theorem sparsevb85e9628d7 : Pack 1437312 1627178778 :=
  sparse_checked [6, 6, 6, 6, 6, 6, 6] 84 12 _ _ tabvb85e9628d7 (by decide) (by decide) (by decide) (by decide)

def tabvb9e3aac845 : Array ℕ := #[7, 6, 5, 5, 6, 13, 13, 13, 5, 4, 4, 5, 13, 13, 13, 4, 3, 3, 4, 13, 13, 13, 3, 2, 2, 3, 13, 13, 13, 2, 1, 1, 2, 13, 13, 13, 1, 0, 0, 1, 13, 13, 13, 1, 0, 0, 1, 13, 13, 13, 2, 1, 1, 2, 13, 13, 13, 3, 2, 2, 3, 13, 13, 13, 4, 3, 3, 4, 13, 13, 13, 5, 4, 4, 5, 13, 13, 13, 6, 5, 5, 6, 7, 8, 9]

theorem sparsevb9e3aac845 : Pack 1442688 1646665949 :=
  sparse_checked [6, 6, 6, 6, 6, 6, 6] 85 12 _ _ tabvb9e3aac845 (by decide) (by decide) (by decide) (by decide)

theorem weakvad04a1218a : Pack 1475840 1705127462 :=
  weak_checked [4, 6, 6, 6, 6, 6, 6, 6] 13 13 _ _ 12 (by decide) (by decide) (by decide) (by decide)
end Erdos142Graded
