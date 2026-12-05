import SignedHomogeneous

/-! Finite sets of positive magnitudes avoiding unit products on four distinct elements. -/
open Finset
namespace RectangularCircumradii.Signed

def Clean (A : Finset ℝ) : Prop := ∀ a∈A, ∀ b∈A, ∀ c∈A, ∀ d∈A,
  a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a*b*c*d≠1

theorem clean_small {A : Finset ℝ} (small : A.card≤3) : Clean A := by
  intro a ha b hb c hc d hd ab ac ad bc bd cd
  have sub : ({a,b,c,d} : Finset ℝ) ⊆ A := by
    intro s hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> assumption
  have bound := card_le_card sub
  simp [ab,ac,ad,bc,bd,cd] at bound
  omega

theorem clean_image {k : ℕ} {x : Fin k → ℝ} (nu : Nonunit x) : Clean (univ.image x) := by
  intro a ha b hb c hc d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨l,_,rfl⟩ := mem_image.mp hc
  obtain ⟨s,_,rfl⟩ := mem_image.mp hd
  intro ij il is jl js ls
  exact nu i j l s (ne_of_apply_ne _ ij) (ne_of_apply_ne _ il) (ne_of_apply_ne _ is)
    (ne_of_apply_ne _ jl) (ne_of_apply_ne _ js) (ne_of_apply_ne _ ls)

theorem clean_selection (S : Finset ℝ) (hp : ∀ s∈S,0<s) {r : ℕ} (hr : r≤S.card)
    (large : 4≤r → 2*r≤S.card+3) : ∃ A⊆S, A.card=r ∧ Clean A := by
  classical
  by_cases small : r≤3
  · obtain ⟨A,sub,sz⟩ := exists_subset_card_eq hr
    exact ⟨A,sub,sz,clean_small (sz ▸ small)⟩
  have r4 : 4≤r := by omega
  let x := S.orderEmbOfFin rfl
  obtain ⟨f,fi,nu⟩ := homogeneous_selection r4 (large r4) x (fun i => hp _ (S.orderEmbOfFin_mem rfl i)) x.strictMono
  refine ⟨univ.image (x ∘ f),?_,?_,clean_image nu⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact S.orderEmbOfFin_mem rfl _
  · rw [card_image_of_injective _ (x.injective.comp fi.injective),card_univ,Fintype.card_fin]

end RectangularCircumradii.Signed
