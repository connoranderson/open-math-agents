import Erdos827Bound.Shadow
open Finset
namespace Erdos827Bound
variable {α : Type*} [DecidableEq α]
def shadowUp (F : Finset (Finset α)) (T : Finset α) : ℕ := #(F.filter (T⊆·))
def shadowDown (F : Finset (Finset α)) (Y : Finset α) : ℕ := #(F.filter (·⊆Y))
def shadowN6 (X : Finset α) (F : Finset (Finset α)) : ℕ :=
  #((X.powersetCard 3).filter (fun T => shadowUp F T=6))
def shadowDelta (X : Finset α) (F : Finset (Finset α)) : ℕ :=
  ∑ Y∈X.powersetCard 5, let k := shadowDown F Y; k*(k-1)*(5-k)
def shadowA (X : Finset α) (F : Finset (Finset α)) : ℕ :=
  ∑ T∈X.powersetCard 3, ((shadowUp F T).choose 2+15-5*(shadowUp F T))
end Erdos827Bound
