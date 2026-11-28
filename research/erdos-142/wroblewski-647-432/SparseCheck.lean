import WeakSparse

namespace Erdos142Graded
open Finset Erdos142Sphere Erdos142Nroot

/-- Midpoint tests on a sparse high digit's active positions. Values above
the common charge remove a position from the digit. -/
theorem sparse_checked (qs : List ℕ) (q e k w : ℕ) (tab : Array ℕ)
    (he : qs.all (fun u => decide (Even u)) = true)
    (h : ∀ a c : Fin q, let b := (a.val+c.val)/2
         a.val+c.val=b+b → tab[a.val]?.getD (e+1)≤e → tab[b]?.getD (e+1)≤e →
         tab[c.val]?.getD (e+1)≤e →
         2*(tab[b]?.getD (e+1))≤tab[a.val]?.getD (e+1)+tab[c.val]?.getD (e+1) ∧
         (tab[a.val]?.getD (e+1)=tab[b]?.getD (e+1) →
          tab[b]?.getD (e+1)=tab[c.val]?.getD (e+1) → a=c))
    (hk : (∑ x∈range q, if tab[x]?.getD (e+1)≤e then
          (row qs e)[e-tab[x]?.getD (e+1)]'(by omega) else 0)=k)
    (hw : (q-1)*radix qs+(radix qs-1)/2≤w) : Pack k w := by
  apply weak_sparse_pack qs q e k w (fun x => tab[x]?.getD (e+1)) he _ _ hk hw
  · intro a ha b hb c hc eq h₁ h₂ h₃
    have mid : (a+c)/2=b := by omega
    have H := h ⟨a,ha⟩ ⟨c,hc⟩
    dsimp only at H
    rw [mid] at H
    exact (H eq h₁ h₂ h₃).1
  · intro a ha b hb c hc eq h₁ h₂ h₃ hab hbc
    have mid : (a+c)/2=b := by omega
    have H := h ⟨a,ha⟩ ⟨c,hc⟩
    dsimp only at H
    rw [mid] at H
    exact congrArg Fin.val ((H eq h₁ h₂ h₃).2 hab hbc)
end Erdos142Graded
