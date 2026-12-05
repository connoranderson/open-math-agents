import SignedCleanSets
import SignedTransfer

/-! Doubled magnitudes in a set of signed hyperbola parameters cannot participate in unit quartets. -/
open Finset Erdos827 EuclideanGeometry
open ConicSigns (squares)
namespace RectangularCircumradii.Signed

noncomputable def doubles (T : Finset ℝ) : Finset ℝ := by
  classical
  exact (squares T).filter fun a => ∃ t∈T, -t∈T ∧ t^2=a

theorem doubles_subset (T : Finset ℝ) : doubles T ⊆ squares T := filter_subset _ _

theorem signed_count (T : Finset ℝ) : T.card ≤ 2*(doubles T).card+((squares T) \ doubles T).card := by
  classical
  let U := squares T
  let D := doubles T
  let S := U \ D
  let f (a : ℝ) := (T.filter fun z => z^2=a).card
  have total : T.card=∑ a∈U, f a :=
    card_eq_sum_card_fiberwise (f:=fun z : ℝ => z^2) (fun _ hz => mem_image_of_mem _ hz)
  have cap (a : ℝ) : f a ≤ 2 := by
    by_cases h : (T.filter (fun z => z^2=a)).Nonempty
    · obtain ⟨v,hv⟩ := h
      apply (card_le_card (t:={v,-v}) _).trans (card_le_two ..)
      intro z hz
      have eq := sq_eq_sq_iff_eq_or_eq_neg.mp ((mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm)
      simpa using eq
    · simp [f,not_nonempty_iff_eq_empty.mp h]
  have one (a : ℝ) (ha : a∈S) : f a ≤ 1 := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp ha
    obtain ⟨v,hv,rv⟩ := mem_image.mp hu
    apply (card_le_card (t:={v}) _).trans (by simp)
    intro z hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((mem_filter.mp hz).2.trans rv.symm) with same|neg
    · exact mem_singleton.mpr same
    · exfalso
      apply hn
      exact mem_filter.mpr ⟨hu, v, hv, neg ▸ (mem_filter.mp hz).1, rv⟩
  have hD : ∑ a∈D,f a ≤ D.card*2 := by simpa using sum_le_sum (s:=D) (fun a _ => cap a)
  have hS : ∑ a∈S,f a ≤ S.card := by simpa using sum_le_sum (s:=S) one
  have du : D∪S=U := union_sdiff_of_subset (doubles_subset T)
  rw [← du,sum_union (show Disjoint D S from disjoint_sdiff)] at total
  change T.card ≤ 2*D.card+S.card
  omega

theorem double_first {T : Finset ℝ} (nz : ∀ t∈T,t≠0) (gp : NoFourConcyclic (T.image point : Set Plane))
    {A B C D : ℝ} (ma : A∈doubles T) (mb : B∈squares T) (mc : C∈squares T) (md : D∈squares T)
    (ab : A≠B) (ac : A≠C) (ad : A≠D) (bc : B≠C) (bd : B≠D) (cd : C≠D) : A*B*C*D≠1 := by
  obtain ⟨_,a,ha,hneg,rfl⟩ := mem_filter.mp ma
  obtain ⟨b,hb,rfl⟩ := mem_image.mp mb
  obtain ⟨c,hc,rfl⟩ := mem_image.mp mc
  obtain ⟨d,hd,rfl⟩ := mem_image.mp md
  intro he
  have one : (a*b*c*d)^2=1^2 := by simpa only [mul_pow,one_pow] using he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp one with pos|neg
  · exact ConicSigns.exclude_one nz gp ha hb hc hd ab ac ad bc bd cd pos
  · exact ConicSigns.exclude_one nz gp hneg hb hc hd (by simpa using ab) (by simpa using ac)
      (by simpa using ad) bc bd cd (by linear_combination -neg)

theorem clean_with_doubles {T A B : Finset ℝ} (nz : ∀ t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (sb : B⊆doubles T) (sa : A⊆squares T)
    (clean : Clean A) : Clean (B∪A) := by
  intro a ha b hb c hc d hd ab ac ad bc bd cd
  have all := union_subset (sb.trans (doubles_subset T)) sa
  have ma := all ha
  have mb := all hb
  have mc := all hc
  have md := all hd
  rcases mem_union.mp ha with da|aa
  · exact double_first nz gp (sb da) mb mc md ab ac ad bc bd cd
  rcases mem_union.mp hb with db|bb
  · simpa only [mul_comm,mul_assoc,mul_left_comm] using
      double_first nz gp (sb db) ma mc md ab.symm bc bd ac ad cd
  rcases mem_union.mp hc with dc|cc
  · simpa only [mul_comm,mul_assoc,mul_left_comm] using
      double_first nz gp (sb dc) ma mb md ac.symm bc.symm cd ab ad bd
  rcases mem_union.mp hd with dd|da
  · simpa only [mul_comm,mul_assoc,mul_left_comm] using
      double_first nz gp (sb dd) ma mb mc ad.symm bd.symm cd.symm ab ac bc
  exact clean a aa b bb c cc d da ab ac ad bc bd cd

end RectangularCircumradii.Signed
