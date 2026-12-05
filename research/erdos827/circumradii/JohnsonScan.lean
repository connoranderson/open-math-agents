import JohnsonTable
open Finset JohnsonTable
namespace JohnsonNine.Scan
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def acceptable (a e q : ℕ) := decide (18≤q → 108*(84-a)+29*(2*e) ≤ 522*a)

/-- The bit at position p records that the p-th triple was included. Branching extends
every downward family, omitting the inclusion branch if an immediate predecessor is absent. -/
def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, a, e, q => acceptable a e q
  | n+1, i, mask, a, e, q =>
    let r := rows[i]!
    check n (i+1) mask a e q &&
      (if r.parents.all (fun j => mask.testBit j) then
        check n (i+1) (mask ||| 2^i) (a+1) (e+r.edges) (q+r.quads)
       else true)

def selected (b : ℕ→Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a,e,q => acceptable a e q
  | n+1, i,a,e,q =>
    if b i then selected b n (i+1) (a+1) (e+rows[i]!.edges) (q+rows[i]!.quads)
    else selected b n (i+1) a e q

def legal (b : ℕ→Bool) := ∀ i < 84, b i=true → ∀ j ∈ rows[i]!.parents, j < i ∧ b j=true

theorem scan_sound (b : ℕ→Bool) (hb : legal b) (n i mask a e q : ℕ) (hi : i+n≤84)
    (hp : ∀ j < i, b j=true → mask.testBit j=true) (hc : check n i mask a e q=true) :
    selected b n i a e q=true := by
  induction n generalizing i mask a e q with
  | zero => exact hc
  | succ n ih =>
    simp only [check,Bool.and_eq_true] at hc
    cases h : b i with
    | false =>
      simp only [selected,h,Bool.false_eq_true,if_false]
      refine ih _ _ _ _ _ (by omega) ?_ hc.1
      intro j hj hbj
      apply hp j _ hbj
      by_contra! hj'
      have : j=i := by omega
      simp_all
    | true =>
      have hpar : rows[i]!.parents.all (fun j => mask.testBit j)=true := by
        apply List.all_eq_true.mpr
        intro j hj
        obtain ⟨hlt,hj'⟩ := hb i (by omega) h j hj
        exact hp j hlt hj'
      simp only [hpar,if_true] at hc
      simp only [selected,h,if_true]
      refine ih _ _ _ _ _ (by omega) ?_ hc.2
      intro j hj hbj
      rw [Nat.testBit_lor]
      by_cases hji : j=i
      · subst j; simp
      · simp [hp j (by omega) hbj]

def tally (b : ℕ→Bool) (v : ℕ→ℕ) : ℕ→ℕ→ℕ
  | 0,_ => 0
  | n+1,i => (if b i then v i else 0) + tally b v n (i+1)

theorem selected_eq (b : ℕ→Bool) (n i a e q : ℕ) :
    selected b n i a e q = acceptable (a+tally b (fun _ => 1) n i)
      (e+tally b (fun j => rows[j]!.edges) n i) (q+tally b (fun j => rows[j]!.quads) n i) := by
  induction n generalizing i a e q with
  | zero => simp [selected,tally]
  | succ n ih =>
    cases h : b i <;> simp [selected,tally,h,ih,Nat.add_assoc]

theorem tally_fin (b : ℕ→Bool) (v : ℕ→ℕ) (n i : ℕ) :
    tally b v n i = ∑ j : Fin n, (if b (i+j.val) then v (i+j.val) else 0) := by
  induction n generalizing i with
  | zero => simp [tally]
  | succ n ih =>
    rw [Fin.sum_univ_succ, tally, ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem outcome (b : ℕ→Bool) (hb : legal b) (hcheck : check 84 0 0 0 0 0=true)
    (hq : 18≤∑ i : Fin 84, if b i.val then rows[i.val]!.quads else 0) :
    108*(84-(∑ i : Fin 84, if b i.val then 1 else 0)) +
        29*(2*∑ i : Fin 84, if b i.val then rows[i.val]!.edges else 0) ≤
      522*(∑ i : Fin 84, if b i.val then 1 else 0) := by
  have h := scan_sound b hb 84 0 0 0 0 0 (by decide) (by simp) hcheck
  rw [selected_eq] at h
  simp only [acceptable,tally_fin,Nat.zero_add,decide_eq_true_eq] at h
  exact h hq

end JohnsonNine.Scan
