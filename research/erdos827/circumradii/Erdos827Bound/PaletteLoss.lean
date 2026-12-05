import Erdos827Bound.ColorwiseFan
import Erdos827Bound.PaletteControl
/-! Quadratic loss in the number of equal-color pairs when some members of a
common palette are deficient at a vertex. -/
open Finset
namespace FanStability
variable {κ : Type*} [DecidableEq κ]

structure LossParameters (q hi maxD C B T U W Q : ℕ) : Prop where
  small : ∀ d ≤ T, (58-d)^2 + C*(if 0 < d then 1 else 0)+(58+U)*d ≤ 3364
  large : ∀ d ≤ maxD, (58-d)^2 + C*(if 0 < d then 1 else 0)+(q+W)*d ≤ 3364
  reserve : ∀ d ≤ T, 0<d → (29+d)^2+B ≤ 841+(58+U)*d
  remaining : ∀ h ≤ hi, ∀ u d : ℕ, h+u=29+d → h^2+q*u ≤ 841+q*d+Q
  enough : ∀ d : ℕ, T<d → Q+B ≤ W*d
  trivialLoss : B ≤ 56

theorem loss_at_vertex (K A : Finset κ) (sub : A⊆K) (a28 : A.card=28) (r : κ) (hr : r∈K) (nr : r∉A)
    (m : κ → ℕ) (mass : (∑s∈K,m s)=1653) (hi : ∀s∈K,m s≤58)
    {q H maxD C B T U W Q : ℕ} (param : LossParameters q H maxD C B T U W Q)
    (every : ∀s∈A,58-m s ≤ maxD) (half : m r≤H) (outside : ∀s∈K,s∉A → s≠r → m s≤q)
    (norm : (∑s∈K,(m s).choose 2)≤46690) :
    2*(∑s∈K,(m s).choose 2)+C*(A.filter (fun s => m s<58)).card+
      (if (∑s∈K,(m s).choose 2) ≤ 46662 then B else 0) ≤ 93380 := by
  classical
  let V := K\A
  let R := V.erase r
  let d (k : κ) := 58-m k
  let D := ∑k∈A,d k
  let I := (A.filter (fun k => m k<58)).card
  have de (k : κ) (hk : k∈A) : m k+d k=58 := by have z:=hi k (sub hk);dsimp [d];omega
  have dLe (k : κ) (hk : k∈A) : d k≤D :=
    single_le_sum (fun _ _ => Nat.zero_le _) hk
  have sm : (∑k∈A,m k)+D=28*58 := by
    have z:=sum_const_nat (s:=A) (m:=58) (f:=fun k=>m k+d k) de
    rwa [sum_add_distrib,a28] at z
  have sumV : (∑k∈V,m k) =29+D := by
    have eq := sum_sdiff sub (f:=m)
    change (∑k∈V,m k)+(∑k∈A,m k)=_ at eq
    omega
  have rv : r∈V := mem_sdiff.mpr ⟨hr,nr⟩
  have ind : (∑k∈A,if 0 < d k then (1:ℕ) else 0)=I := by
    simp [I,d]
  have two (t : ℕ) : 2*t.choose 2+t=t^2 := by
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.choose_succ_succ,Nat.choose_one_right];nlinarith
  have square := sum_congr (s₁:=K) rfl (fun k _ => two (m k))
  rw [sum_add_distrib,←mul_sum,mass] at square
  have tsum := sum_sdiff sub (f:=fun k => (m k)^2)
  change (∑k∈V,(m k)^2)+(∑k∈A,(m k)^2)=_ at tsum
  by_cases zero : D=0
  · have iz : I=0 := by
      rw [←ind,sum_eq_zero]
      intro k hk
      have h:=dLe k hk
      simp [show d k=0 by omega]
    change 2*_+C*I+_≤_
    rw [iz,Nat.mul_zero]
    split_ifs with low <;> have h:=param.trivialLoss <;> omega
  have calcLoss (L : ℕ) (per : ∀k∈A,(m k)^2+C*(if 0 < d k then 1 else 0)+L*d k≤3364)
      (res : (∑k∈V,(m k)^2)+B ≤ 841+L*D) :
      2*(∑k∈K,(m k).choose 2)+C*I+B ≤ 93380 := by
    have collect := sum_le_sum per
    simp only [sum_add_distrib,←mul_sum,ind,sum_const,nsmul_eq_mul,Nat.cast_id,a28] at collect
    change (∑k∈A,(m k)^2)+C*I+L*D≤_ at collect
    omega
  suffices claim : 2*(∑k∈K,(m k).choose 2)+C*I+B≤93380 by
    change 2*_+C*I+_≤_
    split_ifs <;> omega
  by_cases small : D≤T
  · refine calcLoss (58+U) ?_ ?_
    · intro k hk
      have eq := de k hk
      have h := param.small (d k) ((dLe k hk).trans small)
      rwa [show 58-d k=m k by omega] at h
    · have capV (k : κ) (hk : k∈V) : (m k)^2≤(29+D)*m k := by
        have h:=single_le_sum (s:=V) (f:=m) (fun _ _ => Nat.zero_le _) hk
        rw [sumV] at h
        simpa [pow_two] using Nat.mul_le_mul_right (m k) h
      have ub := sum_le_sum capV
      rw [←mul_sum,sumV,←pow_two] at ub
      exact (Nat.add_le_add_right ub B).trans (param.reserve D small (by omega))
  · refine calcLoss (q+W) ?_ ?_
    · intro k hk
      have eq := de k hk
      have h := param.large (d k) (every k hk)
      rwa [show 58-d k=m k by omega] at h
    · have disj := sum_erase_add V m rv
      have split := sum_erase_add V (fun k => (m k)^2) rv
      change (∑k∈R,m k)+m r=_ at disj
      change (∑k∈R,(m k)^2)+(m r)^2=_ at split
      have ub := sum_le_sum (s:=R) (fun k hk => by
        obtain ⟨ne,v⟩ := mem_erase.mp hk
        obtain ⟨inK,notA⟩ := mem_sdiff.mp v
        exact (show (m k)^2≤q*m k by simpa [pow_two] using Nat.mul_le_mul_right (m k) (outside k inK notA ne)))
      rw [←mul_sum] at ub
      have h := param.remaining _ half (∑k∈R,m k) D (by omega)
      have more := param.enough D (by omega)
      rw [add_mul]
      omega

end FanStability
