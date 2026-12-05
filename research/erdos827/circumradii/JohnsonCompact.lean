import JohnsonTree
open Finset JohnsonTable
namespace JohnsonCompact
set_option maxRecDepth 40000

def positivePart (i : Fin 84) := 630-58*rows[i.val]!.edges
def negativePart (i : Fin 84) := 58*rows[i.val]!.edges-630
def quads (i : Fin 84) := rows[i.val]!.quads

def verify : Branch → Finset (Fin 84) → Finset (Fin 84) → Bool
  | .leaf,lo,hi => decide ((∑ i∈hi, quads i) <18 ∨
      9072+(∑ i∈hi,negativePart i) ≤ ∑ i∈lo, positivePart i)
  | .node i y n,lo,hi =>
      verify y (lo ∪ downList i) hi && verify n lo (hi \ upList i)

theorem verified : verify tree ∅ univ=true := by decide +kernel

theorem sound (F : Finset (Fin 84))
    (hd : ∀ i∈F, downList i ⊆ F) (hu : ∀ i, i∉F → Disjoint F (upList i))
    (hq : 18 ≤ ∑ i∈F,quads i) (tr : Branch) (lo hi : Finset (Fin 84))
    (hl : lo ⊆ F) (hh : F ⊆ hi) (hc : verify tr lo hi=true) :
    9072+(∑ i∈F,negativePart i) ≤ ∑ i∈F,positivePart i := by
  induction tr generalizing lo hi with
  | leaf =>
    change decide (_ ∨ _) = true at hc
    rcases of_decide_eq_true hc with hn | hs
    · exact False.elim (Nat.not_lt.mpr (hq.trans (sum_le_sum_of_subset hh)) hn)
    · exact (Nat.add_le_add_left (sum_le_sum_of_subset hh) 9072).trans
        (hs.trans (sum_le_sum_of_subset hl))
  | node i y n ihy ihn =>
    simp only [verify,Bool.and_eq_true] at hc
    obtain ⟨hy,hn⟩ := hc
    by_cases h : i∈F
    · exact ihy _ _ (union_subset hl (hd i h)) hh hy
    · exact ihn _ _ hl (fun x hx => mem_sdiff.mpr ⟨hh hx, disjoint_left.mp (hu i h) hx⟩) hn

theorem bound (F : Finset (Fin 84)) (hd : ∀ i∈F, downList i ⊆ F)
    (hu : ∀ i, i∉F → Disjoint F (upList i)) (hq : 18 ≤ ∑ i∈F,quads i) :
    108*(84-F.card)+29*(2*∑ i∈F,rows[i.val]!.edges) ≤ 522*F.card := by
  have h := sound F hd hu hq tree ∅ univ (empty_subset _) (subset_univ _) verified
  have he (i : Fin 84) : negativePart i + 630 = positivePart i + 58*rows[i.val]!.edges := by
    unfold positivePart negativePart
    omega
  have hsum := sum_congr (s₁:=F) (s₂:=F) rfl (fun i _ => he i)
  simp only [sum_add_distrib, sum_const, ← mul_sum, smul_eq_mul] at hsum
  have hc : F.card≤84 := by simpa using card_le_univ F
  omega

end JohnsonCompact
