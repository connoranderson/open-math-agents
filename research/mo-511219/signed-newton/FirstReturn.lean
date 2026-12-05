import CatalanTail

/-! The first-return convolution and the ballot triangle have the same Pascal
recurrence and agree on the Catalan diagonal. -/
open Finset AssocShell AssocTail
namespace AssocFirstReturn

private def conv (v u : ℕ) : ℤ := ∑ s∈range (u+1), cat s*F (v-s-1) (u-s)

private theorem pascal {v u : ℕ} (bound : u+3≤v) :
    F (v+1) (u+1)=F v (u+1)+F (v+1) u := by
  let m := v-2
  have e := row_step m u (by dsimp [m]; omega)
  rw [show m+3=v+1 by dsimp [m];omega,show m+2=v by dsimp [m];omega] at e
  linarith

private theorem diagonal (u : ℕ) : conv (u+3) u=F (u+3) u := by
  unfold conv
  rw [top_F,sum_range_succ]
  have rest : (∑ s∈range u,cat s*F (u+3-s-1) (u-s))=0 := by
    apply sum_eq_zero
    intro s hs
    have lt := mem_range.mp hs
    rw [show u+3-s-1=(u-s-1)+3 by omega,dead (by omega : u-s-1<u-s),mul_zero]
  rw [rest,Nat.sub_self,F_zero]
  ring

private theorem conv_pascal {v u : ℕ} (bound : u+4≤v) :
    conv (v+1) (u+1)=conv v (u+1)+conv (v+1) u := by
  unfold conv
  rw [sum_range_succ (n:=u+1),sum_range_succ (n:=u+1)]
  simp only [Nat.sub_self,F_zero,mul_one]
  have main : (∑ s∈range (u+1),cat s*F (v+1-s-1) (u+1-s)) =
      (∑ s∈range (u+1),cat s*F (v-s-1) (u+1-s))+
      (∑ s∈range (u+1),cat s*F (v+1-s-1) (u-s)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have small := mem_range.mp hs
    have step := pascal (v:=v-s-1) (u:=u-s) (by omega)
    rw [show v-s-1+1=v+1-s-1 by omega,show u-s+1=u+1-s by omega] at step
    rw [step,mul_add]
  rw [main]
  ring

theorem first_return {v u : ℕ} (bound : u+3≤v) :
    ∑ s∈range (u+1),cat s*F (v-s-1) (u-s) = F v u := by
  change conv v u=F v u
  induction u generalizing v with
  | zero => simp [conv,cat,F_zero]
  | succ u outer =>
    induction v, bound using Nat.le_induction with
    | base => exact diagonal _
    | succ v bound inner =>
      rw [conv_pascal (by omega),inner,outer (by omega),pascal (by omega)]

end AssocFirstReturn
#print axioms AssocFirstReturn.first_return
