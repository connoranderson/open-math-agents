import Seven

namespace Erdos142Cyclic
open Finset

/-- Forbid progressions with nonzero common difference in the cyclic
group, including repetitions when a nonzero step has small order. -/
def safe {m : ℕ} [NeZero m] (k : ℕ) (S : Finset (ZMod m)) : Prop :=
  ∀ a d : ZMod m, d≠0 → ¬ ∀ i : Fin k, a+(i.val:ZMod m)*d∈S

end Erdos142Cyclic
