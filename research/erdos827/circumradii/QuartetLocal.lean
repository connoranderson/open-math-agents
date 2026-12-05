import LocalCandidates
import LinkPatterns
open Finset
namespace LinkWedges
namespace Quartet
set_option linter.unusedSimpArgs false
def A : Finset (Fin 4) := {1,2,3}
def B : Finset (Fin 4) := {0,2,3}
def C : Finset (Fin 4) := {0,1,3}
def D : Finset (Fin 4) := {0,1,2}
private theorem sumFlags (g : Flag (Fin 4) → ℕ) : (∑ w ∈ bareFlags (univ : Finset (Fin 4)), g w) =
    g (A,{B,C}) + g (A,{B,D}) + g (A,{C,D}) + g (B,{A,C}) + g (B,{A,D}) + g (B,{C,D}) + g (C,{A,B}) + g (C,{A,D}) + g (C,{B,D}) + g (D,{A,B}) + g (D,{A,C}) + g (D,{B,C}) := by
  have h : bareFlags (univ : Finset (Fin 4)) = {(A,{B,C}),(A,{B,D}),(A,{C,D}),(B,{A,C}),(B,{A,D}),(B,{C,D}),(C,{A,B}),(C,{A,D}),(C,{B,D}),(D,{A,B}),(D,{A,C}),(D,{B,C})} := by decide
  rw [h]
  simp +decide [Finset.sum_insert, add_assoc]

private theorem sumPairs (g : Finset (Finset (Fin 4)) → ℕ) : (∑ w ∈ barePairs (univ : Finset (Fin 4)) 4, g w) =
    g {A,B} + g {A,C} + g {A,D} + g {B,C} + g {B,D} + g {C,D} := by
  have h : barePairs (univ : Finset (Fin 4)) 4 = {{A,B},{A,C},{A,D},{B,C},{B,D},{C,D}} := by decide
  rw [h]
  simp +decide [Finset.sum_insert, add_assoc]

theorem local_fin {κ : Type*} [DecidableEq κ] (c : Finset (Fin 4) → κ) :
    5*(flags c univ).card ≤ 12*((samePairs c univ 4).card-1) := by
  classical
  rw [flags_filter,samePairs_filter,card_filter,card_filter,sumFlags,sumPairs]
  simp [FlagMono,Mono]
  generalize c A = a
  generalize c B = b
  generalize c C = d
  generalize c D = e
  by_cases hba : b = a
  · subst b
    by_cases hda : d = a
    · subst d
      by_cases hea : e = a
      · subst e
        simp_all [eq_comm]
      ·
        simp_all [eq_comm]
    ·
      by_cases hea : e = a
      · subst e
        simp_all [eq_comm]
      ·
        by_cases hed : e = d
        · subst e
          simp_all [eq_comm]
        ·
          simp_all [eq_comm]
  ·
    by_cases hda : d = a
    · subst d
      by_cases hea : e = a
      · subst e
        simp_all [eq_comm]
      ·
        by_cases heb : e = b
        · subst e
          simp_all [eq_comm]
        ·
          simp_all [eq_comm]
    ·
      by_cases hdb : d = b
      · subst d
        by_cases hea : e = a
        · subst e
          simp_all [eq_comm]
        ·
          by_cases heb : e = b
          · subst e
            simp_all [eq_comm]
          ·
            simp_all [eq_comm]
      ·
        by_cases hea : e = a
        · subst e
          simp_all [eq_comm]
        ·
          by_cases heb : e = b
          · subst e
            simp_all [eq_comm]
          ·
            by_cases hed : e = d
            · subst e
              simp_all [eq_comm]
            ·
              simp_all [eq_comm]
end Quartet
theorem quartet_local {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (c : Finset α → κ) (Q : Finset α) (hQ : Q.card=4) :
    5*(flags c Q).card ≤ 12*((samePairs c Q 4).card-1) := by
  rw [← map_enum hQ, flags_map, samePairs_map, card_map, card_map]
  apply Quartet.local_fin

end LinkWedges
