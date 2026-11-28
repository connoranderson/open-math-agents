import Mathlib
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

namespace Erdos142Cover
open Finset

def eraseBit (a q : ℕ) := a ^^^ (a &&& 2^q)

private lemma eraseBit_ne {a q x : ℕ} (h : q≠x) :
    (eraseBit a q).testBit x = a.testBit x := by
  simp [eraseBit, Nat.testBit_xor,Nat.testBit_and,h]

def Hits (edge : ℕ → ℕ) (allowed dropped : ℕ) (H : Finset ℕ) : Prop :=
  ∀ e, edge e &&& dropped = 0 →
    ∃ x∈H, (edge e).testBit x=true ∧ allowed.testBit x=true

private lemma and_ne_zero {x y i : ℕ} (hx : x.testBit i=true) (hy : y.testBit i=true) :
    x &&& y ≠ 0 := by
  intro h
  have ht : (x&&&y).testBit i=true := by simp [Nat.testBit_and,hx,hy]
  rw [h] at ht
  simp at ht

theorem drop_present {edge A D H} (h : Hits edge A D H) {q} (hq : q∉H) :
    Hits edge (eraseBit A q) D H := by
  intro e he
  obtain ⟨x,hx,h₁,h₂⟩ := h e he
  have hne : q≠x := by rintro rfl; exact hq hx
  exact ⟨x,hx,h₁,(eraseBit_ne hne).trans h₂⟩

theorem drop_hole {edge A D H} (h : Hits edge A D H) (q : ℕ) :
    Hits edge A (D ||| 2^q) (H.erase q) := by
  intro e he
  have hD : edge e &&& D=0 := by
    rw [Nat.and_or_distrib_left] at he
    exact (Nat.or_eq_zero_iff.mp he).1
  obtain ⟨x,hx,h₁,h₂⟩ := h e hD
  have hne : x≠q := by
    rintro rfl
    exact and_ne_zero h₁ (by simp [Nat.testBit_or]) he
  exact ⟨x,mem_erase.mpr ⟨hne,hx⟩,h₁,h₂⟩

def pack (edge : ℕ → ℕ) (A D : ℕ) (used : ℕ) : List ℕ → Bool
  | [] => true
  | e::rest => (edge e &&& D == 0) && ((edge e &&& A) &&& used == 0) &&
      pack edge A D (used ||| (edge e &&& A)) rest

theorem pack_bound {edge A D H} (hit : Hits edge A D H) (used : ℕ) (l : List ℕ)
    (h : pack edge A D used l) : l.length ≤ (H.filter (fun x => !used.testBit x)).card := by
  induction l generalizing used with
  | nil => simp
  | cons e rest ih =>
    simp only [pack,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨hD,hdis⟩,ht⟩ := h
    obtain ⟨x,hx,he,hA⟩ := hit e hD
    have hb : (edge e &&& A).testBit x=true := by simp [Nat.testBit_and,he,hA]
    have hn : used.testBit x=false := by
      cases hh : used.testBit x
      · rfl
      · exact False.elim (and_ne_zero hb hh hdis)
    have hx' : x∈H.filter (fun x => !used.testBit x) := mem_filter.mpr ⟨hx,by simp [hn]⟩
    have hsub : H.filter (fun y => !(used ||| (edge e &&& A)).testBit y) ⊆
        (H.filter (fun y => !used.testBit y)).erase x := by
      intro y hy
      obtain ⟨hy,hb'⟩ := mem_filter.mp hy
      have hn' : (used ||| (edge e &&& A)).testBit y=false := by
        cases hbit : (used ||| (edge e &&& A)).testBit y
        · rfl
        · change (!(used ||| (edge e &&& A)).testBit y) = true at hb'
          simp only [hbit, Bool.not_true, Bool.false_eq_true] at hb'
      simp only [Nat.testBit_or,Bool.or_eq_false_iff] at hn'
      exact mem_erase.mpr ⟨fun h => by subst y; simp_all,mem_filter.mpr ⟨hy,by simp [hn'.1]⟩⟩
    have hcard := card_le_card hsub
    have heq := card_erase_add_one hx'
    have hrest := ih _ ht
    simp only [List.length_cons]
    omega

inductive Tree where
  | empty (e : ℕ)
  | many (l : List ℕ)
  | split (q : ℕ) (yes no : Tree)

def check (edge : ℕ → ℕ) (A D b : ℕ) : Tree → Bool
  | .empty e => (edge e &&& D == 0) && (edge e &&& A == 0)
  | .many l => decide (b < l.length) && pack edge A D 0 l
  | .split q yes no => check edge (eraseBit A q) D b yes &&
      (b == 0 || check edge A (D ||| 2^q) (b-1) no)

theorem sound {edge A D b} (t : Tree) (hc : check edge A D b t) (H : Finset ℕ)
    (hb : H.card ≤ b) (hit : Hits edge A D H) : False := by
  induction t generalizing A D b H with
  | empty e =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨x,_,hx,ha⟩ := hit e hc.1
    exact and_ne_zero hx ha hc.2
  | many l =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have bnd := pack_bound hit 0 l hc.2
    have hs := card_le_card (filter_subset (fun x => !(0:ℕ).testBit x) H)
    omega
  | split q yes no iy ino =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    by_cases hq : q∈H
    · have hcnt := card_erase_add_one hq
      refine ino (hc.2.resolve_left (by omega)) _ (by omega) (drop_hole hit q)
    · exact iy hc.1 _ hb (drop_present hit hq)

abbrev Impossible (edge : ℕ → ℕ) (A D b : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.card ≤ b → Hits edge A D H → False

theorem join {edge A D b q} (hy : Impossible edge (eraseBit A q) D b)
    (hn : Impossible edge A (D ||| 2^q) (b-1)) : Impossible edge A D b := by
  intro H hb h
  by_cases hq : q∈H
  · have hh := card_erase_add_one hq
    exact hn _ (by omega) (drop_hole h q)
  · exact hy _ hb (drop_present h hq)

end Erdos142Cover
