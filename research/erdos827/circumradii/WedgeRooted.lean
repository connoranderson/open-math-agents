import WedgeShape
open Finset
namespace LinkWedges
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

noncomputable def rooted (c : Finset α → κ) (Y : Finset α) (a : α) :=
  (flags c Y).filter (fun w => (support w.2).card=5 ∧ a ∈ w.1 ∧ ∀ U∈w.2, a ∈ U)

end LinkWedges
