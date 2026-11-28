import Mathlib

/-! A progression-free exchange around a reference set is characterized by vertex
covers of its old-point obstruction graphs, forced deletions from pairs of
new points, and progression-freeness of the new points. -/
namespace Erdos142Exchange

def Clash (a b c : ℤ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (a+b=c+c ∨ a+c=b+b ∨ b+c=a+a)

private lemma perm₁ {a b c : ℤ} (h : Clash a b c) : Clash b a c := by
  unfold Clash at *
  omega

private lemma perm₂ {a b c : ℤ} (h : Clash a b c) : Clash c a b := by
  unfold Clash at *
  omega

theorem free_iff {S : Set ℤ} : ThreeAPFree S ↔
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬Clash a b c := by
  constructor
  · intro h a ha b hb c hc hcl
    obtain ⟨hab,hac,hbc,h₁|h₂|h₃⟩ := hcl
    · exact hac (h ha hc hb h₁)
    · exact hab (h ha hb hc h₂)
    · exact hab (h hb ha hc h₃).symm
  · intro h a ha b hb c hc he
    by_contra hn
    apply h a ha b hb c hc
    unfold Clash
    omega

/-- If W is progression-free, a proposed replacement with old deletions D and
new points T works exactly when D hits all single-new-point obstruction edges
and includes the old completions forced by every pair of new points. -/
theorem delete_insert_iff {W D T : Set ℤ} (hW : ThreeAPFree W) :
    ThreeAPFree ((W \ D) ∪ T) ↔ ThreeAPFree T ∧
      (∀ x ∈ T, ∀ a ∈ W, ∀ b ∈ W, Clash x a b → a ∈ D ∨ b ∈ D) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ a ∈ W, Clash a x y → a ∈ D) := by
  constructor
  · intro hf
    have hh := free_iff.mp hf
    refine ⟨hf.mono Set.subset_union_right,?_,?_⟩
    · intro x hx a ha b hb h
      by_contra! hno
      exact hh x (Or.inr hx) a (Or.inl ⟨ha,hno.1⟩) b (Or.inl ⟨hb,hno.2⟩) h
    · intro x hx y hy a ha h
      by_contra hn
      exact hh a (Or.inl ⟨ha,hn⟩) x (Or.inr hx) y (Or.inr hy) h
  · rintro ⟨hT,h₁,h₂⟩
    have one {x a b : ℤ} (hx : x∈T) (ha : a∈W \ D) (hb : b∈W \ D) (hh : Clash x a b) : False :=
      (h₁ x hx a ha.1 b hb.1 hh).elim ha.2 hb.2
    have two {a x y : ℤ} (ha : a∈W \ D) (hx : x∈T) (hy : y∈T) (hh : Clash a x y) : False :=
      ha.2 (h₂ x hx y hy a ha.1 hh)
    apply free_iff.mpr
    rintro a (ha|ha) b (hb|hb) c (hc|hc) h
    · exact free_iff.mp hW a ha.1 b hb.1 c hc.1 h
    · exact one hc ha hb (perm₂ h)
    · exact one hb ha hc (perm₁ h)
    · exact two ha hb hc h
    · exact one ha hb hc h
    · exact two hb ha hc (perm₁ h)
    · exact two hc ha hb (perm₂ h)
    · exact free_iff.mp hT a ha b hb c hc h

end Erdos142Exchange

#print axioms Erdos142Exchange.delete_insert_iff
