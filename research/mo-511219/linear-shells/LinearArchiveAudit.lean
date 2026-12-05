import PolygonLinearShells
import PolymerComplexDisk
import PolygonLinear1024
import PolymerBernoulliDisk

open OMA.S_mo_511219 PolygonPolymer
namespace LinearArchiveAudit

theorem strict_range {n k : ℕ} (hn : 3 ≤ n) (T : Tri n)
    (hk : 1 ≤ k) (hd : 1024 * k ≤ n - 3) :
    s n T (k-1) * s n T (k+1) < (s n T k)^2 := by
  exact PolygonShell.strict_linear_1024 hn T hk hd

theorem zero_free {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (z : ℂ)
    (hz : ‖z‖ ≤ (1 : ℝ) / 56) :
    (partition T T.val).eval₂ (Nat.castRingHom ℂ) z ≠ 0 := by
  exact PolygonPolymer.bernoulli_zero_free hn T z hz

end LinearArchiveAudit

set_option format.width 200
#print axioms PolygonShell.strict_linear_shell
#print axioms PolygonPolymer.shell_polynomial_zero_free
#print axioms PolygonShell.strict_linear_1024
#print axioms PolygonPolymer.bernoulli_zero_free
#print axioms LinearArchiveAudit.strict_range
#print axioms LinearArchiveAudit.zero_free
