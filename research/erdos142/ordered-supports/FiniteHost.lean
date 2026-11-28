import HostCover
import HostCompute
import HostSound
import Profiles

namespace Rank142.Seven

theorem finite_host (w : Fin 7 → Fin 33) (h : BitVec 35)
    (h0 : w 0 = 0) (hmono : StrictMono w)
    (hap : ∀ i : Fin 35, h.getLsbD i.val = true →
      (w (triple i).1 : ℕ) + (w (triple i).2.2 : ℕ) = 2 * (w (triple i).2.1 : ℕ))
    (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) : ∃ t ∈ templates, t &&& h = t := by
  let v (i : Fin 7) := (w i).val
  have hv : v 0 = 0 := congrArg Fin.val h0
  obtain ⟨h4,h5,h6⟩ := covered_tests v h hv hap hc
  have hs (i j : Fin 7) (hi : i < j) : v i < v j := hmono hi
  have hin : 0 < v 1 ∧ v 1 < v 2 ∧ v 2 < v 3 ∧ v 3 < v 4 ∧
      v 4 < v 5 ∧ v 5 < v 6 ∧ v 6 ≤ 32 := by
    have hv1 := hs 0 1 (by decide)
    have hv6 := (w 6).isLt
    exact ⟨hv ▸ hv1,hs 1 2 (by decide),hs 2 3 (by decide),hs 3 4 (by decide),
      hs 4 5 (by decide),hs 5 6 (by decide),Nat.le_of_lt_succ hv6⟩
  exact profile_classified _ h (host_accept _ _ _ _ _ _ hin h4 h5 h6 hosts_checked)
    (host_submask v h hv hap) hc

end Rank142.Seven
