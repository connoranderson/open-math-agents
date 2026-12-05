import Erdos827Bound.Links

open Finset
namespace LinkWedges
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
/-- The support of an unordered family of triangles. -/
def support (p : Finset (Finset α)) : Finset α := p.biUnion id
/-- A triangle family has a common color. -/
def Mono (c : Finset α → κ) (p : Finset (Finset α)) : Prop :=
  ∀ T ∈ p, ∀ U ∈ p, c T = c U

noncomputable def samePairs (c : Finset α → κ) (X : Finset α) (k : ℕ) :
    Finset (Finset (Finset α)) := by
  classical
  exact ((X.powersetCard 3).powersetCard 2).filter (fun p => Mono c p ∧ (support p).card = k)

noncomputable def poor4 (c : Finset α → κ) (X : Finset α) : Finset (Finset α) :=
  (samePairs c X 4).image support

noncomputable def covered (c : Finset α → κ) (X : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact (samePairs c X 5).filter (fun p => ∃ Q ∈ poor4 c X, Q ⊆ support p)

omit [DecidableEq κ] in
theorem mem_samePairs {c : Finset α → κ} {X : Finset α} {k : ℕ} {p : Finset (Finset α)} :
    p ∈ samePairs c X k ↔ (∀ T ∈ p, T ⊆ X ∧ T.card = 3) ∧ p.card = 2 ∧
      Mono c p ∧ (support p).card = k := by
  classical
  simp only [samePairs, mem_filter, mem_powersetCard, subset_iff, and_assoc]

theorem subset_support {p : Finset (Finset α)} {T : Finset α} (h : T ∈ p) :
    T ⊆ support p := by
  intro a ha
  exact mem_biUnion.mpr ⟨T,h,ha⟩

theorem support_subset {p : Finset (Finset α)} {X : Finset α} (h : ∀ T ∈ p, T ⊆ X) :
    support p ⊆ X := by
  intro a ha
  obtain ⟨T, ht, ha⟩ := mem_biUnion.mp ha
  exact h T ht ha

/-- Four triangles of one color around an apex, in cyclic order through the four outer points. -/
def cycleApex (c : Finset α → κ) (Q : Finset α) (a : α) : Prop :=
  a ∉ Q ∧ ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁,b₂,b₃,b₄} ∧
    c {a,b₁,b₂} = c {a,b₂,b₃} ∧ c {a,b₂,b₃} = c {a,b₃,b₄} ∧
    c {a,b₃,b₄} = c {a,b₄,b₁}

end LinkWedges
