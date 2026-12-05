import SeparatedStats
open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocCuts AssocFar
namespace PolygonShell
namespace separated
variable {n : ℕ} {T : Tri n} {L R : Finset (Diag n)} (sep : separated T L R)
include sep

theorem matching_one (dis : Disjoint L R) (one : L.card=1) : matching T (L∪R)=0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨pairs,eq⟩:=mem_filter.mp hp
  have inside : P.biUnion id⊆R := by
    apply biUnion_subset.mpr
    intro e he
    have edge:=(mem_powersetCard.mp pairs).1 he
    have sub : e⊆L∪R := fun x hx=>eq ▸ mem_biUnion.mpr ⟨e,he,hx⟩
    rcases sep.pure_edge edge sub with el|er
    · have size:=(mem_powersetCard.mp (conflicts_two T edge)).2
      have :=card_le_card el
      omega
    · exact er
  obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0<L.card)
  exact disjoint_left.mp dis hx (inside (eq.symm ▸ mem_union_left R hx))

theorem matching_two (dis : Disjoint L R) (two : L.card=2) (two' : R.card=2) :
    matching T (L∪R)=h T L*h T R := by
  classical
  have ne : L≠R := by
    rintro rfl
    simp at dis
    simp [dis] at two
  have iffP (P : Finset (Finset (Diag n))) :
      P∈(conflictPairs T).powersetCard 2 ∧ P.biUnion id=L∪R ↔
      L∈conflictPairs T ∧ R∈conflictPairs T ∧ P={L,R} := by
    constructor
    · rintro ⟨pairs,eq⟩
      obtain ⟨sub,sz⟩:=mem_powersetCard.mp pairs
      have bound : P⊆{L,R} := by
        intro e he
        have edge:=sub he
        have es:=(mem_powersetCard.mp (conflicts_two T edge)).2
        have raw : e⊆L∪R := fun x hx=>eq ▸ mem_biUnion.mpr ⟨e,he,hx⟩
        rcases sep.pure_edge edge raw with l|r
        · exact mem_insert.mpr (.inl (eq_of_subset_of_card_le l (by omega)))
        · exact mem_insert.mpr (.inr (mem_singleton.mpr (eq_of_subset_of_card_le r (by omega))))
      have same:=eq_of_subset_of_card_le bound (by rw [card_pair ne,sz])
      rw [same] at sub
      exact ⟨sub (mem_insert_self ..),sub (mem_insert_of_mem (mem_singleton_self R)),same⟩
    · rintro ⟨l,r,rfl⟩
      exact ⟨mem_powersetCard.mpr ⟨insert_subset l (singleton_subset_iff.mpr r),card_pair ne⟩,
        by simp only [biUnion_insert,singleton_biUnion,id_eq]⟩
  have family : ((conflictPairs T).powersetCard 2).filter (fun P=>P.biUnion id=L∪R) =
      ({{L,R}}:Finset _).filter (fun _=>L∈conflictPairs T ∧ R∈conflictPairs T) := by
    ext P
    simp only [mem_filter,mem_singleton,iffP]
    tauto
  rw [matching,family,h_pair _ _ two,h_pair _ _ two']
  split_ifs <;> simp [*]

theorem total_add (dis : Disjoint L R) :
    totalCorrection T (L∪R)=totalCorrection T L+totalCorrection T R := by
  classical
  let G (S : Finset (Diag n)) := (S.powersetCard 3).filter (fun U=>2≤h T U)
  have val (S : Finset (Diag n)) : totalCorrection T S=∑U∈G S,tripleCorrection T U := by
    simp only [totalCorrection,G,sum_filter]
  have fam : G (L∪R)=G L∪G R := by
    ext U
    simp only [G,mem_filter,mem_powersetCard,mem_union]
    constructor
    · rintro ⟨⟨sub,sz⟩,two⟩
      rcases sep.pure_triple dis sub sz two with l|r
      · exact .inl ⟨⟨l,sz⟩,two⟩
      · exact .inr ⟨⟨r,sz⟩,two⟩
    · rintro (⟨⟨l,sz⟩,two⟩|⟨⟨r,sz⟩,two⟩)
      · exact ⟨⟨l.trans subset_union_left,sz⟩,two⟩
      · exact ⟨⟨r.trans subset_union_right,sz⟩,two⟩
  have dd : Disjoint (G L) (G R) := by
    apply disjoint_left.mpr
    intro U hl hr
    obtain ⟨l,sz⟩:=mem_powersetCard.mp (mem_filter.mp hl).1
    have r:=(mem_powersetCard.mp (mem_filter.mp hr).1).1
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0<U.card)
    exact disjoint_left.mp dis (l hx) (r hx)
  rw [val,val,val,fam,sum_union dd]

end separated

theorem total_small {n : ℕ} (T : Tri n) (S : Finset (Diag n)) (small : S.card≤2) :
    totalCorrection T S=0 := by
  simp only [totalCorrection,powersetCard_eq_empty.mpr (show S.card<3 by omega),sum_empty]

theorem total_three {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (sz : S.card=3) :
    totalCorrection T S=tripleCorrection T S := by
  have single : S.powersetCard 3={S} := by rw [←sz,powersetCard_self]
  rw [totalCorrection,single,sum_singleton]
  split
  · rfl
  · have rows:=joint_triples hn T S sub sz
    unfold tripleRows at rows
    unfold tripleCorrection
    rcases rows with e|e|e|e|e <;> simp only [Prod.mk.injEq] at e <;> omega

end PolygonShell
#print axioms PolygonShell.separated.matching_two
#print axioms PolygonShell.separated.total_add
