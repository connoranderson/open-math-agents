import Erdos827Bound.ShadowStats

open Finset
namespace Erdos827Bound
variable {α : Type*} [DecidableEq α]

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


private theorem tangent (j b : ℕ) : 2*j*b ≤ (b*b-b)+j*(j+1) := by
  have jb : b≤b*b := Nat.le_self_pow (by decide : 2≠0) b |> (by simpa [pow_two] using ·)
  have h (u v : ℤ) : 0≤(u-v)*(u-v-1) := by
    by_cases hh : u≤v
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hh := h (b:ℤ) (j:ℤ)
  zify [jb] at *
  nlinarith

set_option maxHeartbeats 900000 in
/-- MacChan1203's second-moment shadow inequality with the slack from
triple degrees away from five or six and intermediate quintet occupancies retained. -/
theorem shadow37_slack {X : Finset α} {F : Finset (Finset α)}
    (hX : #X=37) (hf : F ⊆ X.powersetCard 4) :
    20*#(upperShadow X F) + 8*shadowA X F + shadowDelta X F ≤ 20*(25*#F+6*#(X.powersetCard 3)) ∧
    4*#F ≤ 5*#(X.powersetCard 3)+shadowN6 X F+2*shadowA X F ∧
    ∀j : ℕ, 5*#(upperShadow X F)+8*j*#F ≤ 165*#F+j*(j+1)*#(X.powersetCard 3) := by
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
  have hDown : (∑ y ∈ Y, #(down y)) = #F*33 := by
    calc _ = ∑ a ∈ F, #(Y.filter (a ⊆ ·)) :=
             swapCount Y F (fun y a => a ⊆ y)
         _ = #F*33 := sum_const_nat fun a ha => by
              dsimp [Y]
              rw [card_filter_powersetCard_subset a X 5 (face ha).1 (by rw [(face ha).2]; decide),
                (face ha).2, hX]; decide
  have hShadow : (∑ y ∈ Y, if 0 < #(down y) then 1 else 0 : ℕ) = #(upperShadow X F) := by
    rw [sum_boole]
    apply congrArg Finset.card
    ext y
    simp [Y,upperShadow,down,card_pos,Finset.Nonempty]

  have hp (b : ℕ) : 2*b.choose 2 + b = b*b := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith
  have pos (b : ℕ) : 5*b ≤ b.choose 2+15 := by
    by_cases h : b≤11
    · interval_cases b <;> decide
    · have hh := Nat.mul_le_mul_right b (by omega : 11≤b)
      have hv := hp b
      omega
  have apl (b : ℕ) : 2*(b.choose 2+15-5*b)+10*b = (b*b-b)+30 := by
    have h := hp b
    have h' := pos b
    omega
  have lower : 2 * shadowA X F + 10*(∑ t∈T,#(up t)) =
      (∑ t∈T,#(up t).offDiag) + 30*#T := by
    change 2*(∑ t∈T,((#(up t)).choose 2+15-5*(#(up t)))) + 10*(∑ t∈T,#(up t)) = _
    rw [mul_sum,mul_sum,← sum_add_distrib]
    have hw := sum_congr (s₁:=T) (s₂:=T) rfl (fun t _ => apl (#(up t)))
    simp_rw [offDiag_card]
    rw [Nat.mul_comm 30 (#T)]
    simpa [sum_add_distrib] using hw
  have upper : 20*(∑ y∈Y,if 0 < #(down y) then 1 else 0 : ℕ) +
      4*(∑ y∈Y,#(down y).offDiag) + shadowDelta X F ≤ 20*(∑ y∈Y,#(down y)) := by
    change 20*(∑ y∈Y,if 0 < #(down y) then 1 else 0 : ℕ) +
      4*(∑ y∈Y,#(down y).offDiag) + (∑ y∈Y,#(down y)*(#(down y)-1)*(5-#(down y))) ≤ _
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro y hy
    have h := card_le_card (show down y ⊆ y.powersetCard 4 from fun a ha =>
      mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,(face (mem_filter.mp ha).1).2⟩)
    rw [card_powersetCard,(mem_powersetCard.mp hy).2] at h
    rw [offDiag_card]
    generalize #(down y) = k at *
    change k≤5 at h
    interval_cases k <;> decide
  have extent (b : ℕ) : b ≤ 5+(if b=6 then 1 else 0)+2*(b.choose 2+15-5*b) := by
    by_cases h : b≤12
    · interval_cases b <;> decide
    · have hh := Nat.mul_le_mul_right b (by omega : 12≤b)
      have hv := apl b
      omega
  have total := sum_le_sum (s:=T) (fun t _ => extent (#(up t)))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,← mul_sum] at total
  change (∑ t∈T,#(up t)) ≤ #T*5 + shadowN6 X F + 2*shadowA X F at total
  have tang (j : ℕ) : 2*j*(∑t∈T,#(up t)) ≤ (∑t∈T,#(up t).offDiag)+ j*(j+1)*#T := by
    rw [mul_sum]
    have h := sum_le_sum (s:=T) (fun t _ => tangent j (#(up t)))
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    simp only [offDiag_card]
    simpa [Nat.mul_comm (#T) (j*(j+1))] using h
  have upper0 : 5*#(upperShadow X F)+#O≤5*(#F*33) := by
    rw [hDown,hShadow,hYr] at upper
    omega
  rw [hTr,hUp] at lower
  rw [hDown,hShadow,hYr] at upper
  rw [hUp] at total
  change 20*#(upperShadow X F) + 8*shadowA X F + shadowDelta X F ≤ 20*(25*#F+6*#T) ∧
    4*#F ≤ 5*#T + shadowN6 X F + 2*shadowA X F ∧ _
  refine ⟨by omega,by omega,?_⟩
  intro j
  have h := tang j
  rw [hUp,hTr] at h
  have a : 2*j*(#F*4)=8*j*#F := by ring
  rw [a] at h
  change 5*#(upperShadow X F)+8*j*#F ≤ 165*#F+j*(j+1)*#T
  omega

/-- A lower bound on the aggregate count of partially occupied quintets strengthens the
25D+6t incidence bound at 37 points. -/
theorem shadow37_strengthened {X : Finset α} {F : Finset (Finset α)}
    (hX : #X=37) (hf : F ⊆ X.powersetCard 4)
    (crossing : 108*shadowN6 X F ≤ 29*shadowDelta X F) :
    145*#(upperShadow X F)+108*#F ≤
      145*(25*#F+6*#(X.powersetCard 3))+135*#(X.powersetCard 3) := by
  obtain ⟨h₁,h₂,_⟩ := shadow37_slack hX hf
  omega

end Erdos827Bound
