import QuintLocal
import Erdos827Bound.RootedTransport
import Erdos827Bound.Quintet

open Classical Finset
namespace LinkWedges

/-- On five vertices, each full flag is covered by a singleton collision or a rooted four-cycle. -/
theorem quintet_local {α κ : Type*} [DecidableEq α] [DecidableEq κ] {c : Finset α → κ}
    {Y : Finset α} (hY : Y.card = 5)
    (cap : ∀ P ⊆ Y, P.card=2 → ∀ r, ((Y \ P).filter (fun z => c (insert z P)=r)).card ≤ 2) :
    ((flags c Y).filter (fun w => (support w.2).card=5)).card ≤ (covered c Y).card +
      2*(Y.filter (fun a => cycleApex c (Y.erase a) a)).card :=
  quintet_local_of_rooted cap (fun a ha => rooted_bound_of_fin cap hY a ha Quint.rooted_fin)

end LinkWedges
