import FifthLow
open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Fifth

private theorem product_sub {n : ℕ} (hn : 2≤n) {T : Tri n} {L R : Finset (Diag n)}
    (ind : Independent T L R) {P : Finset (Diag n)} (sub : P⊆L∪R) :
    minWeight T P=minWeight T (P∩L)*minWeight T (P∩R) := by
  have eq : (P∩L)∪(P∩R)=P := by
    rw [←inter_union_distrib_left,inter_eq_left.mpr sub]
  have small : Independent T (P∩L) (P∩R) :=
    ⟨ind.dis.mono inter_subset_right inter_subset_right,
      fun _ ha _ hb=>ind.profile_mul _ (ha.trans inter_subset_right) _ (hb.trans inter_subset_right)⟩
  simpa only [eq] using minWeight_product hn small

private theorem split_term_zero {n : ℕ} (hn : 3≤n) {T : Tri n} {L R P : Finset (Diag n)}
    (sub : L∪R⊆T.val) (ind : Independent T L R) (small : L.card≤2) (pos : 0<L.card)
    (total : (L∪R).card=5) (mark : P∈(L∪R).powersetCard 2) (off : P≠L) :
    minWeight T P*minWeight T ((L∪R)\P)=0 := by
  obtain ⟨p,psz⟩:=mem_powersetCard.mp mark
  have all : (P∩L)∪(P∩R)=P := by rw [←inter_union_distrib_left,inter_eq_left.mpr p]
  have pc:=card_union_of_disjoint (ind.dis.mono (inter_subset_right (s₁:=P)) (inter_subset_right (s₁:=P)))
  rw [all,psz] at pc
  have rightSize:=card_union_of_disjoint ind.dis
  have subL : P∩L⊆L:=inter_subset_right
  have subR : P∩R⊆R:=inter_subset_right
  have cl:=card_le_card subL
  have cr:=card_le_card subR
  have neq : (P∩L).card≠2 ∨ L.card≠2 := by
    by_contra! h
    obtain ⟨pa,la⟩:=h
    have eq1 : P∩L=P := eq_of_subset_of_card_le inter_subset_left (by omega)
    have eq2 : P∩L=L := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact off (eq1.symm.trans eq2)
  have split : (P∩L).card=1 ∨ L.card-(P∩L).card=1 ∨ R.card-(P∩R).card=1 := by omega
  rw [product_sub (by omega) ind p,product_sub (by omega) ind sdiff_subset]
  have es (A : Finset (Diag n)) : ((L∪R)\P)∩A=A\(P∩A) ↔ A⊆L∪R := by
    constructor
    · intro e x hx
      by_cases xp : x∈P
      · exact p xp
      · have h : x∈A\(P∩A):=mem_sdiff.mpr ⟨hx,fun hit=>xp (mem_inter.mp hit).1⟩
        rw [←e] at h
        exact (mem_sdiff.mp (mem_inter.mp h).1).1
    · intro a;ext x;simp only [mem_inter,mem_sdiff]
      exact ⟨fun h=>⟨h.2,fun z=>h.1.2 z.1⟩,fun h=>⟨⟨a h.1,fun z=>h.2 ⟨z,h.1⟩⟩,h.1⟩⟩
  rw [(es L).mpr subset_union_left,(es R).mpr subset_union_right]
  rcases split with one|one|one
  · rw [minWeight_one hn T _ (subL.trans (subset_union_left.trans sub)) one];ring
  · rw [minWeight_one hn T _ (sdiff_subset.trans (subset_union_left.trans sub)) (by rwa [card_sdiff_of_subset subL])];ring
  · rw [minWeight_one hn T _ (sdiff_subset.trans (subset_union_right.trans sub)) (by rwa [card_sdiff_of_subset subR])];ring

private theorem split_left {n : ℕ} (hn : 3≤n) {T : Tri n} {L R : Finset (Diag n)}
    (sub : L∪R⊆T.val) (ind : Independent T L R) (small : L.card≤2) (pos : 0<L.card)
    (total : (L∪R).card=5) : quintic T (L∪R)=0 := by
  rw [quintic,minWeight_product (by omega) ind,mixed]
  by_cases two : L.card=2
  · rw [sum_eq_single L]
    · have rem : (L∪R)\L=R := by
        simp [union_sdiff_distrib,sdiff_eq_left.mpr ind.dis.symm]
      rw [rem,sub_self]
    · intro P hp ne
      exact split_term_zero hn sub ind small pos total hp ne
    · exact fun out=>(out (mem_powersetCard.mpr ⟨subset_union_left,two⟩)).elim
  · have z : ∑P∈(L∪R).powersetCard 2,minWeight T P*minWeight T ((L∪R)\P)=0 := by
      apply sum_eq_zero
      intro P hp
      apply split_term_zero hn sub ind small pos total hp
      rintro rfl
      exact two (mem_powersetCard.mp hp).2
    rw [z,minWeight_one hn T _ (subset_union_left.trans sub) (by omega)]
    ring

theorem quintic_split {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (size : S.card=5) (cut : splitFace T S) : quintic T S=0 := by
  obtain ⟨L,R,rfl,dis,l,r,prod⟩:=cut
  have ind : Independent T L R:=⟨dis,prod⟩
  have sum:=card_union_of_disjoint dis
  by_cases sm : L.card≤2
  · exact split_left hn sub ind sm (card_pos.mpr l) size
  · rw [union_comm] at sub size ⊢
    exact split_left hn sub ind.symm (by rw [card_union_of_disjoint dis.symm] at size;omega) (card_pos.mpr r) size

theorem nextWeight_split {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (size : S.card=4) (cut : splitFace T S) : nextWeight T S=0 := by
  obtain ⟨L,R,rfl,dis,l,r,prod⟩:=cut
  have ind : Independent T L R:=⟨dis,prod⟩
  have left : L⊆T.val:=subset_union_left.trans sub
  have right : R⊆T.val:=subset_union_right.trans sub
  have a:=card_pos.mpr l
  have b:=card_pos.mpr r
  rw [card_union_of_disjoint dis] at size
  rw [nextWeight_product (by omega) ind]
  rcases (by omega : L.card=1 ∨ R.card=1 ∨ L.card=2 ∧ R.card=2) with one|one|⟨two,other⟩
  · rw [minWeight_one hn T _ left one,nextWeight_small hn T _ left (by omega)];ring
  · rw [minWeight_one hn T _ right one,nextWeight_small hn T _ right (by omega)];ring
  · rw [nextWeight_small hn T _ left (by omega),nextWeight_small hn T _ right (by omega)];ring

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.quintic_split
#print axioms PolygonShell.Fifth.nextWeight_split
