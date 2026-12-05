import Mathlib

open Finset
namespace Erdos827Bound
variable {α : Type*} [DecidableEq α]

/-- The five-element upper shadow of a family of four-sets, inside X. -/
def upperShadow (X : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (X.powersetCard 5).filter fun S => ∃ A ∈ F, A ⊆ S

private theorem inter_le_three {A B : Finset α} (ha : #A = 4) (hb : #B = 4) (hne : A ≠ B) :
    #(A ∩ B) ≤ 3 := by
  by_contra! h
  have ea : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have eb : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (ea.symm.trans eb)

private theorem swapCount {A B : Type*} (s : Finset A) (t : Finset B) (p : A → B → Prop)
    [∀ a b, Decidable (p a b)] : (∑ a ∈ s, #(t.filter (p a))) = ∑ b ∈ t, #(s.filter (p · b)) := by
  simp_rw [card_eq_sum_ones,sum_filter]
  exact sum_comm

private theorem quadratic (q : ℕ) : 10*q ≤ q*q-q + 30 := by
  by_cases h : q ≤ 10
  · interval_cases q <;> decide
  · have hh : 11 ≤ q := by omega
    have h' := Nat.mul_le_mul_right q hh
    omega

set_option maxHeartbeats 900000 in
/-- MacChan1203's shadow bound via the second factorial moment of the number of poor four-faces. -/
theorem shadow60 {X : Finset α} {F : Finset (Finset α)}
    (hX : #X = 60) (hf : F ⊆ X.powersetCard 4) :
    #(upperShadow X F) ≤ 48*#F + 6*#(X.powersetCard 3) := by
  classical
  let Y := X.powersetCard 5
  let T := X.powersetCard 3
  let down (y : Finset α) := F.filter (· ⊆ y)
  let up (t : Finset α) := F.filter (t ⊆ ·)
  let O := F.offDiag.filter fun p => #(p.1 ∩ p.2) = 3
  have face {a : Finset α} (ha : a ∈ F) := mem_powersetCard.mp (hf ha)
  have keyI {a b : Finset α} (ha : a ∈ F) (hb : b ∈ F) (hne : a ≠ b) :=
    inter_le_three (face ha).2 (face hb).2 hne
  have hTr : (∑ t ∈ T, #(up t).offDiag) = #O := by
    calc _ = ∑ t ∈ T, #(O.filter (fun p => p.1 ∩ p.2 = t)) := by
            apply sum_congr rfl
            intro t ht
            have ht3 := (mem_powersetCard.mp ht).2
            congr 1
            ext ⟨a,b⟩
            simp only [mem_offDiag, mem_filter, up, O]
            constructor
            · rintro ⟨⟨ha,hta⟩,⟨hb,htb⟩,hne⟩
              have hti := subset_inter hta htb
              have h := card_le_card hti
              have h' := keyI ha hb hne
              have e := eq_of_subset_of_card_le hti (by omega)
              exact ⟨⟨⟨ha,hb,hne⟩,by omega⟩,e.symm⟩
            · rintro ⟨⟨⟨ha,hb,hne⟩,_⟩,e⟩
              subst t
              exact ⟨⟨ha,inter_subset_left⟩,⟨hb,inter_subset_right⟩,hne⟩
         _ = #O := by
           rw [sum_card_fiberwise_eq_card_filter]
           apply congrArg Finset.card
           apply filter_true_of_mem
           intro p hp
           obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
           exact mem_powersetCard.mpr ⟨(inter_subset_left (s₂ := p.2)).trans (face ha).1,
             (mem_filter.mp hp).2⟩
  have hYr : (∑ y ∈ Y, #(down y).offDiag) = #O := by
    calc _ = ∑ y ∈ Y, #(O.filter (fun p => p.1 ∪ p.2 = y)) := by
            apply sum_congr rfl
            intro y hy
            have hy5 := (mem_powersetCard.mp hy).2
            congr 1
            ext ⟨a,b⟩
            simp only [mem_offDiag, mem_filter, down, O]
            constructor
            · rintro ⟨⟨ha,hay⟩,⟨hb,hby⟩,hne⟩
              have hu := card_le_card (union_subset hay hby)
              have hi := keyI ha hb hne
              have e := card_union_add_card_inter a b
              have ha4 := (face ha).2
              have hb4 := (face hb).2
              exact ⟨⟨⟨ha,hb,hne⟩,by omega⟩,
                eq_of_subset_of_card_le (union_subset hay hby) (by omega)⟩
            · rintro ⟨⟨⟨ha,hb,hne⟩,_⟩,e⟩
              subst y
              exact ⟨⟨ha,subset_union_left⟩,⟨hb,subset_union_right⟩,hne⟩
         _ = #O := by
           rw [sum_card_fiberwise_eq_card_filter]
           apply congrArg Finset.card
           apply filter_true_of_mem
           intro p hp
           obtain ⟨hab,h3⟩ := mem_filter.mp hp
           obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
           have h := card_union_add_card_inter p.1 p.2
           obtain ⟨hax,ha4⟩ := face ha
           obtain ⟨hbx,hb4⟩ := face hb
           exact mem_powersetCard.mpr ⟨union_subset hax hbx,by omega⟩
  have hUp : (∑ t ∈ T, #(up t)) = #F*4 := by
    calc _ = ∑ a ∈ F, #(T.filter (· ⊆ a)) :=
             swapCount T F (fun t a => t ⊆ a)
         _ = #F*4 := sum_const_nat fun a ha => by
              have e : T.filter (· ⊆ a) = a.powersetCard 3 := by
                ext t
                simp only [T,mem_filter,mem_powersetCard]
                exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (face ha).1,h.2⟩,h.1⟩⟩
              rw [e,card_powersetCard,(face ha).2]; decide
  have hDown : (∑ y ∈ Y, #(down y)) = #F*56 := by
    calc _ = ∑ a ∈ F, #(Y.filter (a ⊆ ·)) :=
             swapCount Y F (fun y a => a ⊆ y)
         _ = #F*56 := sum_const_nat fun a ha => by
              dsimp [Y]
              rw [card_filter_powersetCard_subset a X 5 (face ha).1 (by rw [(face ha).2]; decide),
                (face ha).2, hX]; decide
  have hShadow : (∑ y ∈ Y, if 0 < #(down y) then 1 else 0 : ℕ) = #(upperShadow X F) := by
    rw [sum_boole]
    apply congrArg Finset.card
    ext y
    simp [Y,upperShadow,down,card_pos,Finset.Nonempty]
  have hLower : 10 * (∑ t ∈ T, #(up t)) ≤ (∑ t ∈ T, #(up t).offDiag) + 30*#T := by
    calc _ = ∑ t ∈ T, 10 * #(up t) := mul_sum ..
         _ ≤ ∑ t ∈ T, (#(up t).offDiag + 30) := sum_le_sum fun t _ => by
            rw [offDiag_card]; exact quadratic _
         _ = _ := by rw [sum_add_distrib]; simp [Nat.mul_comm]
  have hUpper : 5*(∑ y ∈ Y, if 0 < #(down y) then 1 else 0 : ℕ) +
      (∑ y ∈ Y, #(down y).offDiag) ≤ 5*(∑ y ∈ Y, #(down y)) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have h := card_le_card (show down y ⊆ y.powersetCard 4 from fun a ha =>
      mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,(face (mem_filter.mp ha).1).2⟩)
    rw [card_powersetCard,(mem_powersetCard.mp hy).2] at h
    rw [offDiag_card]
    generalize #(down y) = q at *
    change q ≤ 5 at h
    interval_cases q <;> decide
  rw [hUp,hTr] at hLower
  rw [hShadow,hYr,hDown] at hUpper
  change #(upperShadow X F) ≤ 48*#F + 6*#T
  omega

/-- The aggregate arithmetic once the 4-shadow bound, common-vertex bound and wedge count are available. -/
theorem impossible60 (E D P C G H : ℕ)
    (hD : D+H=E) (he : E ≤ 51330) (hl : 2*E+P ≤ 2977140)
    (hs : G ≤ 48*D+6*34220) (hc : C ≤ P)
    (hw : 20*E ≤ 5*C+212*H+15*34220)
    (hn : 5461512+C ≤ G+P) : False := by omega

end Erdos827Bound
