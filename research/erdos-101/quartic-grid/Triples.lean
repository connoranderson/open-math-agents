import DivisorBound

namespace Erdos101Quartic
open Finset

@[ext] structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def Triple.sum (v : Triple) := v.x+v.y+v.z
def Triple.squares (v : Triple) := v.x^2+v.y^2+v.z^2
def gaps (v : Triple) := (v.y-v.x,v.z-v.y)

def divisorMax (bound : ℕ) := (range (bound+1)).sup (fun m => m.divisors.card)

private theorem moments_gap (v : Triple) (h1 : v.x≤v.y) (h2 : v.y≤v.z) :
    6*v.squares=2*v.sum^2+4*qnorm (gaps v).1 (gaps v).2 := by
  obtain ⟨a,b,c⟩ := v
  change a≤b at h1; change b≤c at h2
  dsimp [Triple.squares,Triple.sum,gaps,qnorm]
  generalize he : b-a=u
  generalize hf : c-b=w
  have hb : b=a+u := by omega
  have hc : c=b+w := by omega
  rw [hc,hb]; ring

/-- Ordered triples with prescribed first two moments in an interval of H+1
integer positions are bounded in number by the maximum divisor count up to H². -/
theorem triple_count {S Q H : ℕ} (A : Finset Triple)
    (valid : ∀ v∈A, v.x<v.y ∧ v.y<v.z ∧ v.z≤H ∧ v.sum=S ∧ v.squares=Q) :
    A.card≤divisorMax (H^2) := by
  classical
  by_cases empty : A=∅
  · simp [empty]
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨tx,ty,tz,ts,tq⟩ := valid t ht
  let K := qnorm (gaps t).1 (gaps t).2
  have eq (v : Triple) (hv : v∈A) : qnorm (gaps v).1 (gaps v).2=K := by
    obtain ⟨x,y,_,s,q⟩ := valid v hv
    have f := moments_gap v x.le y.le
    have g := moments_gap t tx.le ty.le
    rw [s,q] at f
    rw [ts,tq] at g
    dsimp [K]
    omega
  have inj : Set.InjOn gaps (A : Set Triple) := by
    intro p hp v hv same
    obtain ⟨x,y,_,s,_⟩ := valid p hp
    obtain ⟨x',y',_,s',_⟩ := valid v hv
    have e1 := congrArg Prod.fst same
    have e2 := congrArg Prod.snd same
    dsimp [gaps] at e1 e2
    dsimp [Triple.sum] at s s'
    ext <;> omega
  have hK : K≤H^2 := by
    let u := (gaps t).1; let v := (gaps t).2
    have le : u+v≤H := by dsimp [u,v,gaps]; omega
    change qnorm u v≤H^2
    exact (by unfold qnorm; nlinarith only [Nat.zero_le (u*v)] : qnorm u v≤(u+v)^2).trans (Nat.pow_le_pow_left le 2)
  have num := norm_reps_le_divisors (K:=K) (A.image gaps) (by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨zx,zy,_,_,_⟩ := valid z hz
    exact ⟨Nat.sub_pos_of_lt zx,Nat.sub_pos_of_lt zy,eq z hz⟩)
  rw [card_image_of_injOn inj] at num
  exact num.trans (Finset.le_sup (f:=fun m : ℕ => m.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le hK)))

end Erdos101Quartic

#print axioms Erdos101Quartic.triple_count
