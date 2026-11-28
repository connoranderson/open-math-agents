import OMAStatements.S_oeis_a080239

namespace OMA.S_oeis_a080239
open Finset

private theorem step (n : ℕ) : a (n+4) = a n + (n+4).fib := by
  unfold a
  rw [show (n+4)/4=n/4+1 by omega,sum_range_succ']
  simp only [mul_zero,Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  omega

private theorem fib_product_step (i j : ℕ) :
    (i+2).fib*(j+2).fib = i.fib*j.fib+(i+j+2).fib := by
  rw [show i+j+2=i+(j+1)+1 by omega,Nat.fib_add i (j+1)]
  simp only [Nat.fib_add_two]
  ring

private theorem blocks (k s : ℕ) (hs : s<4) :
    a (4*k+s)=(2*k+2).fib*(2*k+s).fib := by
  induction k with
  | zero =>
    interval_cases s <;> decide
  | succ k ih =>
    rw [show 4*(k+1)+s=(4*k+s)+4 by omega,step,ih,
      show 2*(k+1)+2=(2*k+2)+2 by omega,show 2*(k+1)+s=(2*k+s)+2 by omega,
      fib_product_step,show 2*k+2+(2*k+s)+2=4*k+s+4 by omega]

private lemma cassini (k : ℕ) :
    (2*k+1).fib^2 + (2*k+1).fib*(2*k+2).fib = (2*k+2).fib^2+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hx : (2*(k+1)+1).fib=(2*k+1).fib+(2*k+2).fib := by
      rw [show 2*(k+1)+1=(2*k+1)+2 by omega,Nat.fib_add_two]
    have hy : (2*(k+1)+2).fib=(2*k+2).fib+(2*(k+1)+1).fib := by
      rw [show 2*(k+1)+2=(2*k+2)+2 by omega,Nat.fib_add_two,show 2*k+2+1=2*(k+1)+1 by omega]
    rw [hy,hx]
    nlinarith only [ih]

private lemma last_block (k : ℕ) :
    (2*k+4).fib*(2*k+1).fib = (2*k+2).fib*(2*k+3).fib+1 := by
  have h3 : (2*k+3).fib=(2*k+1).fib+(2*k+2).fib := by
    rw [show 2*k+3=(2*k+1)+2 by omega,Nat.fib_add_two]
  have h4 : (2*k+4).fib=(2*k+2).fib+(2*k+3).fib := by
    rw [show 2*k+4=(2*k+2)+2 by omega,Nat.fib_add_two]
  rw [h4,h3]
  nlinarith only [cassini k]

end OMA.S_oeis_a080239

open OMA.S_oeis_a080239 in
theorem OMA.solution : type_of% @OMA.S_oeis_a080239.main := by
  intro n _
  let k := n/4
  let s := n%4
  have hs : s<4 := Nat.mod_lt _ (by decide)
  have hn : n=4*k+s := by dsimp [k,s]; omega
  rw [hn,blocks k s hs]
  unfold p q
  rw [show (4*k+s)%4=s by omega]
  interval_cases s <;> simp only [Nat.reduceEqDiff,ite_true,ite_false,Nat.sub_zero]
  · congr 2 <;> omega
  · congr 2 <;> omega
  · congr 2 <;> omega
  · rw [show 2*((4*k+3+3)/2-(4*k+3+3)/4)=2*k+4 by omega,
      show 2*k+4-3=2*k+1 by omega,last_block]
    omega
