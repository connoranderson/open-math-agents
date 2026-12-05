import SeparatedCorrections
import LocalShellCorrections

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts AssocFar
namespace PolygonShell

private theorem split_one_three {n : ℕ} (hn : 3≤n) {T : Tri n} {L R : Finset (Diag n)}
    (sub : L∪R⊆T.val) (ind : Independent T L R) (one : L.card=1) (three : R.card=3) :
    quarticCorrection T (L∪R)=0 := by
  have left : L⊆T.val:=subset_union_left.trans sub
  have right : R⊆T.val:=subset_union_right.trans sub
  have sep : separated T L R:=fun _ ha _ hb=>ind.clear hn left right ha hb
  have sz:=card_union_of_disjoint ind.dis
  have low:=ind.min_mul (by omega : 2≤n) (Subset.rfl) (Subset.rfl)
  rw [minimum_small hn T L left (by omega)] at low
  have lh:=h_bound T L
  rw [one] at lh
  norm_num at lh
  simp only [lh,add_zero,one_mul] at low
  simp only [minimum,show (L∪R).card=4 by omega,three] at low
  rw [quarticCorrection,low,sep.h_add ind.dis,sep.matching_one ind.dis one,sep.total_add ind.dis,
    total_small T L (by omega),total_three hn T R right three,tripleCorrection,lh]
  push_cast
  ring

private theorem split_two_two {n : ℕ} (hn : 3≤n) {T : Tri n} {L R : Finset (Diag n)}
    (sub : L∪R⊆T.val) (ind : Independent T L R) (two : L.card=2) (two' : R.card=2) :
    quarticCorrection T (L∪R)=0 := by
  have left : L⊆T.val:=subset_union_left.trans sub
  have right : R⊆T.val:=subset_union_right.trans sub
  have sep : separated T L R:=fun _ ha _ hb=>ind.clear hn left right ha hb
  have sz:=card_union_of_disjoint ind.dis
  have low:=ind.min_mul (by omega : 2≤n) (Subset.rfl) (Subset.rfl)
  rw [minimum_small hn T L left two.le,minimum_small hn T R right two'.le] at low
  simp only [minimum,show (L∪R).card=4 by omega] at low
  rw [quarticCorrection,low,sep.h_add ind.dis,sep.matching_two ind.dis two two',sep.total_add ind.dis,
    total_small T L two.le,total_small T R two'.le]
  push_cast
  ring

theorem correction_disconnected_split {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=4) (cut : splitFace T S) : quarticCorrection T S=0 := by
  obtain ⟨L,R,rfl,dis,l,r,p⟩:=cut
  have ind : Independent T L R:=⟨dis,p⟩
  have sizes:=card_union_of_disjoint dis
  have lp:=card_pos.mpr l
  have rp:=card_pos.mpr r
  have sizes' : (L.card=1 ∧ R.card=3) ∨ (L.card=2 ∧ R.card=2) ∨ (L.card=3 ∧ R.card=1) := by omega
  rcases sizes' with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact split_one_three hn sub ind a b
  · exact split_two_two hn sub ind a b
  · rw [union_comm] at sub ⊢
    exact split_one_three hn sub ind.symm b a

private theorem three_edge_linked {n : ℕ} (T : Tri n) (S : Finset (Diag n))
    (sz : S.card=4) (three : h T S=3) (m : matching T S=1) : linked T S := by
  refine ⟨card_pos.mp (by omega),?_⟩
  intro L R eq dis l r
  by_contra! clear
  have sep : separated T L R:=clear
  have sizes:=card_union_of_disjoint dis
  have lp:=card_pos.mpr l
  have rp:=card_pos.mpr r
  have sizes' : (L.card=1 ∧ R.card=3) ∨ (L.card=2 ∧ R.card=2) ∨ (L.card=3 ∧ R.card=1) := by rw [eq,sz] at sizes;omega
  rcases sizes' with ⟨one,_⟩|⟨two,two'⟩|⟨_,one⟩
  · have z:=sep.matching_one dis one
    rw [eq,m] at z
    contradiction
  · have a:=h_bound T L
    have b:=h_bound T R
    rw [two] at a;rw [two'] at b
    norm_num at a b
    have z:=sep.h_add dis
    rw [eq,three] at z
    omega
  · have z:=sep.symm.matching_one dis.symm one
    rw [union_comm,eq,m] at z
    contradiction

/-- A positive fourth correction requires a four-diagonal path; its maximum is five. -/
theorem quartet_upper {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=4) :
    quarticCorrection T S≤(if linked T S ∧ h T S=3 then (5:ℤ) else 0) := by
  classical
  rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,labels,model⟩|split
  · obtain rfl : m=7 := by omega
    have eh : h T S=h U U.val := labels ▸ model.h_eq (Subset.rfl)
    have em : matching T S=matching U U.val := labels ▸ model.matching_eq (Subset.rfl)
    have ez : quarticCorrection T S=quarticCorrection U U.val := by
      rw [←labels,quarticCorrection,model.residual_eq (Subset.rfl),model.h_eq (Subset.rfl),
        model.matching_eq (Subset.rfl),model.totalCorrection_eq (Subset.rfl)]
      rfl
    by_cases pos : linked T S ∧ h T S=3
    · rw [if_pos pos,ez]
      rcases Heptagon.corrections U with e|e|e|e <;> simp only [Prod.mk.injEq] at e <;> rw [e.2.2.2] <;> decide
    · rw [if_neg pos,ez]
      have exclude (a : h U U.val=3) (b : matching U U.val=1) : False :=
        pos ⟨three_edge_linked T S sz (eh.trans a) (em.trans b),eh.trans a⟩
      rcases Heptagon.corrections U with e|e|e|e
      all_goals simp only [Prod.mk.injEq] at e
      · exact (exclude e.1 e.2.1).elim
      · exact (exclude e.1 e.2.1).elim
      · exact (exclude e.1 e.2.1).elim
      · rw [e.2.2.2];decide
  · rw [correction_disconnected_split hn T S sub sz split]
    split <;> decide

end PolygonShell
#print axioms PolygonShell.quartet_upper
