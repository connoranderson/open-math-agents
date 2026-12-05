import Erdos827Bound.JohnsonCard
import Erdos827Bound.JohnsonLower
open Finset JohnsonTable
namespace JohnsonNine

private theorem adjacent_data {T U : Finset (Fin 9)} (ht : T.card=3) (hu : U.card=3)
    (hadj : (T∩U).card=2) : weight U≠weight T ∧
    (weight U<weight T → ∃x y,x<y ∧ y∈T ∧ x∉T ∧ U=insert x (T.erase y)) := by
  classical
  have ct := card_sdiff_add_card_inter T U
  have cu := card_sdiff_add_card_inter U T
  rw [inter_comm] at cu
  obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : (U\T).card=1)
  obtain ⟨y,hy⟩ := card_eq_one.mp (by omega : (T\U).card=1)
  have hxm : x∈U\T := hx ▸ mem_singleton_self x
  have hym : y∈T\U := hy ▸ mem_singleton_self y
  have hxi : x∉T∩U := fun hi => (mem_sdiff.mp hxm).2 (mem_inter.mp hi).1
  have hyi : y∉T∩U := fun hi => (mem_sdiff.mp hym).2 (mem_inter.mp hi).2
  have xt : insert x (T∩U)=U := by rw [insert_eq,← hx,inter_comm,sdiff_union_inter]
  have yt : insert y (T∩U)=T := by rw [insert_eq,← hy,sdiff_union_inter]
  have wu := congrArg weight xt
  have wt := congrArg weight yt
  simp only [weight,sum_insert hxi,sum_insert hyi] at wu wt
  have ne : x.val≠y.val := fun h => (mem_sdiff.mp hxm).2 (Fin.ext h ▸ (mem_sdiff.mp hym).1)
  refine ⟨by unfold weight;omega,fun hl => ⟨x,y,?_,(mem_sdiff.mp hym).1,(mem_sdiff.mp hxm).2,?_⟩⟩
  · unfold weight at hl
    change x.val<y.val
    omega
  · have e : T.erase y=T∩U := by rw [← sdiff_singleton_eq_erase,← hy,sdiff_sdiff_self_left]
    rw [e,xt]

private def lowerF (F : Finset (Finset (Fin 9))) (T : Finset (Fin 9)) :=
  F.filter (fun U => (T∩U).card=2 ∧ weight U<weight T)
private def upperF (F : Finset (Finset (Fin 9))) (T : Finset (Fin 9)) :=
  F.filter (fun U => (T∩U).card=2 ∧ weight T<weight U)

private theorem lowerF_eq {F : Finset (Finset (Fin 9))} (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3)
    (hd : downward F) {T : Finset (Fin 9)} (ht : T∈F) : lowerF F T=lowers T := by
  ext U
  simp only [lowerF,lowers,mem_filter]
  refine ⟨fun h => ⟨hF h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  obtain ⟨x,y,hxy,hy,hx,e⟩ := (adjacent_data (mem_powersetCard.mp (hF ht)).2 (mem_powersetCard.mp h.1).2 h.2.1).2 h.2.2
  rw [e]
  exact lower_any hd ht hxy hy hx

private theorem split_degree {F : Finset (Finset (Fin 9))} (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3) (T : Finset (Fin 9)) (ht : T∈F) :
      (F.filter (fun U => (T∩U).card=2)).card = (lowerF F T).card + (upperF F T).card := by
    classical
    have dis : Disjoint (lowerF F T) (upperF F T) := by
      refine disjoint_left.mpr fun U hu hu' => ?_
      exact (mem_filter.mp hu).2.2.not_gt (mem_filter.mp hu').2.2
    rw [← card_union_of_disjoint dis]
    congr 1
    ext U
    simp only [lowerF,upperF,mem_filter,mem_union]
    constructor
    · rintro ⟨hu,hadj⟩
      have ne := (adjacent_data (mem_powersetCard.mp (hF ht)).2 (mem_powersetCard.mp (hF hu)).2 hadj).1
      rcases ne.lt_or_gt with h|h
      · exact Or.inl ⟨hu,hadj,h⟩
      · exact Or.inr ⟨hu,hadj,h⟩
    · rintro (⟨h,a,_⟩|⟨h,a,_⟩) <;> exact ⟨h,a⟩

private theorem sum_symmetric (F : Finset (Finset (Fin 9))) : (∑ T∈F,(lowerF F T).card) = ∑ T∈F,(upperF F T).card := by
    simp only [lowerF,upperF,card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun U _ => sum_congr rfl (fun T _ => by rw [inter_comm]))

private theorem internal_lower {F : Finset (Finset (Fin 9))} (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3) :
    internal F = 2*(∑ T∈F,(lowerF F T).card) := by
  unfold internal
  rw [sum_congr rfl (fun T ht => split_degree hF T ht),sum_add_distrib,← sum_symmetric,← two_mul]

private theorem rowsum (F : Finset (Finset (Fin 9))) :
    (∑ i : Fin 84, if tri i∈F then (lowers (tri i)).card else 0) =
    (∑ i : Fin 84, if tri i∈F then rows[i.val]!.edges else 0) := by
  apply sum_congr rfl
  intro i hi
  by_cases ht : tri i∈F
  · rw [if_pos ht,if_pos ht]
    exact table_lowers_aux i
  · rw [if_neg ht,if_neg ht]

theorem table_internal {F : Finset (Finset (Fin 9))} (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3)
    (hd : downward F) : internal F = 2*(∑ i : Fin 84, if tri i∈F then rows[i.val]!.edges else 0) := by
  rw [internal_lower hF]
  apply congrArg (2*·)
  calc _ = ∑ T∈F,(lowers T).card := sum_congr rfl (fun T ht => congrArg Finset.card (lowerF_eq hF hd ht))
       _ = _ := (table_sum hF (fun T => (lowers T).card)).trans (rowsum F)

end JohnsonNine
