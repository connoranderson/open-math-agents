import JohnsonCertificate
import JohnsonCompression
import Erdos827Bound.JohnsonTransport

open Finset
namespace JohnsonNine

/-- The directed-cut inequality for all families on the finite nine-point model. -/
theorem finite_cut {F : Finset (Finset (Fin 9))} (hF : F ⊆ (univ : Finset (Fin 9)).powersetCard 3)
    (hQ : 18 ≤ tetrahedra F) : 108*(84-F.card)+29*internal F ≤ 522*F.card :=
  finite_cut_of hF hQ (fun _ h => exists_downward h) (fun _ h hd hq => finite_shifted h hd hq)

/-- A nine-set with eighteen four-sets avoiding all members of A forces at least
108/29 directed crossing neighbors per triple in A in the Johnson graph. -/
theorem expansion {α : Type*} [DecidableEq α] {B : Finset α} (hB : B.card=9)
    {A : Finset (Finset α)} (hA : A⊆B.powersetCard 3)
    (hgood : 18≤((B.powersetCard 4).filter (fun Q => ∀ T∈Q.powersetCard 3,T∉A)).card) :
    108*A.card ≤ 29*(∑ T∈A,((B.powersetCard 3 \ A).filter (fun U => (T∩U).card=2)).card) :=
  expansion_of_finite hB hA hgood (fun _ h hq => finite_cut h hq)

end JohnsonNine
