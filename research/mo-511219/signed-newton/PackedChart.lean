import Mathlib
open Finset
namespace PolygonShell.PackedChart
variable {α : Type*}

/-- Histogram encoded in base b, one unit in the digit for each index. -/
def pack (b:ℕ) (s:Finset α) (f:α→ℕ) : ℕ :=∑i∈s,b^f i
private def tail (b:ℕ) (s:Finset α) (f:α→ℕ) (k:ℕ) : ℕ :=
  ∑ i∈s, if k≤f i then b^(f i-k) else 0

private theorem split (b:ℕ) (s:Finset α) (f:α→ℕ) (k:ℕ) :
    tail b s f k=(s.filter (fun i=>f i=k)).card + b*tail b s f (k+1) := by
  classical
  simp only [tail,card_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (f i) k with lo|eq|hi
  · simp [Nat.not_le.mpr lo,lo.ne,show ¬k+1≤f i by omega]
  · simp [eq]
  · simp only [if_pos (by omega : k≤f i),if_neg hi.ne',if_pos (by omega : k+1≤f i),zero_add]
    rw [show f i-k=(f i-(k+1))+1 by omega,pow_succ,mul_comm]

private theorem decode_tail (b:ℕ) (s:Finset α) (f:α→ℕ) (big:s.card<b) (k:ℕ) :
    pack b s f/b^k=tail b s f k := by
  induction k with
  | zero=>simp [tail,pack]
  | succ k ih=>
    rw [pow_succ,←Nat.div_div_eq_div_mul,ih,split,Nat.add_mul_div_left _ _ (by omega : 0<b)]
    have h:((s.filter (fun i=>f i=k)).card)<b:=(card_filter_le ..).trans_lt big
    rw [Nat.div_eq_of_lt h,zero_add]

theorem digit_count (b:ℕ) (s:Finset α) (f:α→ℕ) (big:s.card<b) (k:ℕ) :
    pack b s f/b^k%b=(s.filter (fun i=>f i=k)).card := by
  rw [decode_tail b s f big k,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((card_filter_le ..).trans_lt big)]

end PolygonShell.PackedChart
#print axioms PolygonShell.PackedChart.digit_count
