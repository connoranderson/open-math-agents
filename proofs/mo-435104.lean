import OMAStatements.S_mo_435104
import Mathlib

/-!
# A closed sum for every rational entry of A358612

Mikhail Kurkov asked for a closed form in
https://mathoverflow.net/questions/435104. The OEIS entry A358612 also
records his later binary-block recurrence, and the TrureTuring project
formalized the associated binary-weight row-edge formula. The proof here
works directly from the rational recurrences in the original question.

The mask product counts paths of integer weight. Each unmarked digit
contributes the current state; marking a one contributes one and raises
the state. Splitting on the least significant mask bit gives the transfer
H(2n+b,k)=k H(n,k)+b H(n,k-1). The finite expression k H(n,k)+H(n,k-1)
then satisfies both source recurrences. We also identify the precise
support, the second column and the Stirling rows.
-/

namespace OMA.S_mo_435104
open Finset

lemma marks_cons {t : ℕ} (a : Bool) (u : Fin t → Bool) :
    marks (Fin.cons a u)=a.toNat+marks u := by
  unfold marks
  rw [Fin.sum_univ_succ]
  simp

lemma weight_cons {t : ℕ} (a b : Bool) (bits u : Fin t → Bool) :
    pathWeight (Fin.cons a bits) (Fin.cons b u) =
    (if b then a.toNat else 1+marks u) * pathWeight bits u := by
  have h₀ : (∑ j : Fin (t+1), if 0 < j then Bool.toNat ((Fin.cons (α:=fun _ : Fin (t+1) => Bool) b u) j) else 0)=marks u := by
    rw [Fin.sum_univ_succ];simp [marks]
  have h₁ (i : Fin t) : (∑ j : Fin (t+1), if i.succ < j then Bool.toNat ((Fin.cons (α:=fun _ : Fin (t+1) => Bool) b u) j) else 0)=
      ∑ j : Fin t, if i < j then (u j).toNat else 0 := by
    rw [Fin.sum_univ_succ];simp
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h₀,h₁]

lemma sum_cons_masks {t : ℕ} (f : (Fin (t+1) → Bool) → ℕ) :
    (∑ u, f u) = (∑ v : Fin t → Bool, f (Fin.cons true v)) +
      ∑ v : Fin t → Bool, f (Fin.cons false v) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Bool)) f,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

lemma word_transfer (a : Bool) (w : List Bool) (k : ℕ) : wordSum (a::w) k =
    k*wordSum w k + if a then wordSum w (k-1) else 0 := by
  have hget : (a::w).get=Fin.cons a w.get := by funext i;exact Fin.cases rfl (fun _ => rfl) i
  unfold wordSum
  rw [hget]
  refine (sum_cons_masks (fun u : Fin (w.length+1) → Bool => if marks u+1=k then pathWeight (Fin.cons a w.get) u else 0)).trans ?_
  simp only [marks_cons,weight_cons,Bool.toNat_true,Bool.toNat_false,↓reduceIte,Bool.false_eq_true,zero_add]
  rw [Finset.mul_sum]
  have hs₁ (v : Fin w.length → Bool) : (1+marks v+1=k) ↔ (marks v+1=k-1) := by omega
  have hs₂ (v : Fin w.length → Bool) :
      (if marks v+1=k then (1+marks v)*pathWeight w.get v else 0) =
      k*(if marks v+1=k then pathWeight w.get v else 0) := by
    split_ifs with hv <;> simp_all [Nat.add_comm]
  simp_rw [hs₁,hs₂]
  cases a <;> simp [add_comm]

lemma wordSum_nil (k : ℕ) : wordSum [] k=if k=1 then 1 else 0 := by
  by_cases hk : k=1
  · subst k;simp [wordSum,marks,pathWeight]
  · simp [wordSum,marks,hk,Ne.symm hk]

lemma wordSum_zero (w : List Bool) : wordSum w 0=0 := by simp [wordSum]

lemma H_bit (a : Bool) (n k : ℕ) (h : n=0 → a=true) :
    H (n.bit a) k=k*H n k + if a then H n (k-1) else 0 := by
  unfold H;rw [Nat.bits_append_bit _ _ h,word_transfer]

@[simp] lemma H_zero (n : ℕ) : H n 0=0 := wordSum_zero _
@[simp] lemma H_init (k : ℕ) : H 0 k=if k=1 then 1 else 0 := by simp [H,wordSum_nil]

end OMA.S_mo_435104

namespace OMA.S_mo_435104

def countQ (n k : ℕ) : ℚ := H n k
def closed (n k : ℕ) : ℚ := (k:ℚ)*countQ n k + countQ n (k-1)

lemma entries_bit (b : Bool) (n : ℕ) (h : n=0 → b=true) :
    entries (n.bit b)=if b then fun (k : ℕ) => (k:ℚ)*entries n k+entries n (k-1) else evenRow (entries n) := by
  unfold entries;rw [Nat.binaryRec_eq _ _ (Or.inr h)]

lemma countQ_odd (n k : ℕ) : countQ (n.bit true) k=closed n k := by
  simp only [countQ,closed,H_bit _ _ _ (fun _ => rfl),↓reduceIte,Nat.cast_add,Nat.cast_mul]

lemma countQ_even (n k : ℕ) (hn : n ≠ 0) : countQ (n.bit false) k=(k:ℚ)*countQ n k := by
  simp only [countQ,H_bit _ _ _ (fun hn' => (hn hn').elim),Bool.false_eq_true,↓reduceIte,add_zero,Nat.cast_mul]

lemma closed_odd (n k : ℕ) : closed (n.bit true) k=(k:ℚ)*closed n k+closed n (k-1) := by
  change (k:ℚ)*countQ (n.bit true) k+countQ (n.bit true) (k-1)=_
  rw [countQ_odd,countQ_odd]

lemma closed_even (n k : ℕ) (hn : n ≠ 0) :
    closed (n.bit false) (k+2)=(k+2:ℚ)*closed n (k+2)+closed n (k+1)-
      (closed (n.bit false) (k+1)+closed n (k+1))/(k+1:ℚ) := by
  simp only [closed,countQ_even n _ hn,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  simp only [show k+2-1=k+1 by omega,Nat.cast_add,Nat.cast_one]
  have h : (k:ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

lemma closed_zero (n : ℕ) : closed n 0=0 := by simp [closed,countQ]
lemma closed_one (n : ℕ) : closed n 1=1 := by
  have h (j : ℕ) : H j 1=1 := by
    induction j using Nat.binaryRec' with
    | zero => simp
    | bit b j hc ih => rw [H_bit _ _ _ hc];cases b <;> simp [ih]
  simp [closed,countQ,h]

lemma entries_formula (n : ℕ) : ∀ k, entries n k=closed n k := by
  induction n using Nat.binaryRec' with
  | zero =>
    intro k
    rcases k with _|(_|(_|k)) <;> simp [entries,closed,countQ]
  | bit b n hb ih =>
    cases b
    · intro k
      induction k with
      | zero => rw [entries_bit _ _ hb,closed_zero];rfl
      | succ k ihk =>
        cases k with
        | zero => rw [entries_bit _ _ hb,closed_one];rfl
        | succ k =>
          simp only [entries_bit false n hb,Bool.false_eq_true,↓reduceIte] at ihk ⊢
          rw [evenRow,ihk,ih,ih,closed_even n k (fun h => by simpa using hb h)]
    · intro k
      rw [entries_bit _ _ hb,closed_odd]
      simp [ih]

lemma all_ones (r : ℕ) : ∀ k, entries (2^r-1) k=Nat.stirlingSecond (r+2) k := by
  induction r with
  | zero =>
    intro k
    rcases k with _|(_|(_|k))
    · rfl
    · rfl
    · rfl
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp [entries]
  | succ r ih =>
    have he : 2^(r+1)-1 = (2^r-1).bit true := by
      rw [pow_succ,Nat.bit_true];change 2^r*2-1=2*(2^r-1)+1
      have : 0 < 2^r := by positivity
      omega
    rw [he]
    intro k
    rw [entries_bit _ _ (fun _ => rfl)]
    cases k with
    | zero => simp [ih]
    | succ k =>
      simp only [↓reduceIte,Nat.add_sub_cancel,ih,Nat.stirlingSecond_succ_succ,
        Nat.cast_add,Nat.cast_mul,Nat.cast_one]

private lemma product_pos {a b : ℕ} : 0 < a*b ↔ 0 < a ∧ 0 < b := by
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff]

/-- The closed sum is positive at exactly the binary-weight support described by the author. -/
lemma H_pos_iff (n : ℕ) : ∀ k, 0 < H n k ↔ 0 < k ∧ k ≤ n.bits.count true+1 := by
  induction n using Nat.binaryRec' with
  | zero =>
    intro k;rw [H_init];simp only [Nat.zero_bits,List.count_nil];split_ifs <;> omega
  | bit b n h ih =>
    intro k
    rw [H_bit _ _ _ h,Nat.bits_append_bit _ _ h]
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte,add_zero,List.count_cons_of_ne (by decide : false ≠ true),
        product_pos,ih]
      omega
    · simp only [↓reduceIte,List.count_cons_self,Nat.add_pos_iff_pos_or_pos,product_pos,ih]
      omega

lemma entries_pos_iff (n k : ℕ) :
    0 < entries n k ↔ 0 < k ∧ k ≤ n.bits.count true+2 := by
  have hh : entries n k=((k*H n k + H n (k-1):ℕ):ℚ) := by simpa [closed,countQ] using entries_formula n k
  rw [hh,Nat.cast_pos,Nat.add_pos_iff_pos_or_pos,product_pos,H_pos_iff,H_pos_iff]
  omega

lemma second_column (n : ℕ) : entries n 2=2*(n:ℚ)+1 := by
  have h₁ (n : ℕ) : H n 1=1 := by simpa [closed,countQ] using closed_one n
  have he : H n 2=n := by
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b n h ih =>
      rw [H_bit _ _ _ h]
      cases b <;> simp [ih,h₁,Nat.bit]
  simpa [closed,countQ,he,h₁] using entries_formula n 2

theorem closed_stirling :
    (∀ (n k : ℕ), 0 < k → entries n k=((k*H n k + H n (k-1):ℕ):ℚ)) ∧
    (∀ (r k : ℕ), 0 < k → entries (2^r-1) k = Nat.stirlingSecond (r+2) k) := by
  refine ⟨fun n k _ => ?_,fun r k _ => all_ones r k⟩
  simpa [closed,countQ] using entries_formula n k

end OMA.S_mo_435104
theorem OMA.solution : type_of% @OMA.S_mo_435104.main := OMA.S_mo_435104.closed_stirling

