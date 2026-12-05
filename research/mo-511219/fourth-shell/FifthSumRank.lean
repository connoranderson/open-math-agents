import FifthFour

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell.Fifth

theorem rank_five {n : ℕ} (hn : 3≤n) (T : Tri n) (hd : 5≤T.val.card) :
    (∑ S ∈ T.val.powersetCard 5, (minimum T S : ℤ)) =
    (T.val.card.choose 5 : ℤ) + ((T.val.card-2).choose 3 : ℤ) * (conflictPairs T).card +
    ((T.val.card-3).choose 2 : ℤ) * totalE T +
    ((T.val.card : ℤ)-4) * ((conflictPairs T).card.choose 2 - (tripleClass T 2 : ℤ) -
      3*tripleClass T 3 + totalZ T) +
    (∑ S ∈ T.val.powersetCard 5, mixed T S) + ∑ S ∈ T.val.powersetCard 5, quintic T S := by
  classical
  let weight (r : ℕ) := ∑A ∈ T.val.powersetCard r, minWeight T A
  have hs := rank_transform (fun S => (minimum T S : ℤ)) T.val 5
  change _ = ∑ i ∈ range (5+1), ((T.val.card-i).choose (5-i):ℤ)*weight i at hs
  have z : weight 0=1 := by simp [weight,minWeight_empty]
  have o : weight 1=0 := by
    apply sum_eq_zero
    intro A h
    obtain ⟨sub,c⟩:=mem_powersetCard.mp h
    exact minWeight_one hn T A sub c
  have two : weight 2=(conflictPairs T).card := by
    dsimp only [weight]
    rw [sum_two hn T T.val (Subset.rfl)]
    unfold h AssocMarked.RankThree.count
    rw [filter_true_of_mem (fun A (ha : A∈conflictPairs T)=>(mem_powersetCard.mp (conflicts_two T ha)).1)]
  have three : weight 3=totalE T := by
    apply sum_congr rfl
    intro A ha
    obtain ⟨sub,c⟩:=mem_powersetCard.mp ha
    exact minWeight_three hn T A sub c
  have four : weight 4=(conflictPairs T).card.choose 2-(tripleClass T 2 : ℤ)-3*tripleClass T 3+totalZ T := by
    rw [←sum_match_eq hn T,totalZ,←sum_add_distrib]
    apply sum_congr rfl
    intro A ha
    obtain ⟨sub,c⟩:=mem_powersetCard.mp ha
    exact minWeight_four hn T A sub c
  have five : weight 5=(∑ A∈T.val.powersetCard 5,mixed T A)+∑ A∈T.val.powersetCard 5,quintic T A := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro A _
    simp [quintic]
  rw [hs]
  simp only [sum_range_succ,sum_range_zero,z,o,two,three,four,five]
  norm_num [Nat.choose_one_right, Nat.cast_sub (show 4≤T.val.card by omega)]
  ring

end PolygonShell.Fifth

#print axioms PolygonShell.Fifth.rank_five
