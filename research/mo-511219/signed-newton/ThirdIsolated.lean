import Mathlib

/-! Interchanging a flip past two independent neighbors leaves at most
the two orderings of the other two flips. -/
namespace AssocFar

theorem six_orders_isolated {V A : Type*} [DecidableEq V] (g : V → A → V)
    (v : V) (a b c : A)
    (ac : g (g v a) c = g (g v c) a) (bc : g (g v b) c = g (g v c) b)
    (afterA : g (g (g v a) b) c = g (g (g v a) c) b)
    (afterB : g (g (g v b) a) c = g (g (g v b) c) a) :
    ({g (g (g v a) b) c, g (g (g v a) c) b, g (g (g v b) a) c, g (g (g v b) c) a,
      g (g (g v c) a) b, g (g (g v c) b) a} : Finset V).card ≤ 2 := by
  let P:=g (g (g v a) b) c
  let Q:=g (g (g v b) a) c
  apply le_trans _ (Finset.card_le_two (a:=P) (b:=Q))
  apply Finset.card_le_card
  dsimp only [P,Q]
  rw [←ac,←bc,←afterA,←afterB]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
  tauto

end AssocFar
#print axioms AssocFar.six_orders_isolated
