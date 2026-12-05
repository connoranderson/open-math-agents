import CleanGeometry
import Conflict
import DeletedDistance

/-! Compatible initial flips may be taken in any order and realize their deletion distance. -/
open Finset OMA.S_mo_511219 AssocCuts
open scoped Classical

namespace AssocFar

theorem state_adj {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)}
    (ha : clean T A) {e : Diag n} (fresh : e∉A) (next : clean T (insert e A)) :
    (assoc n).Adj (state hn T A ha) (state hn T (insert e A) next) := by
  classical
  have old : e∈changed T A :=
    mem_union_left _ (mem_sdiff.mpr ⟨next.1 (mem_insert_self ..),fresh⟩)
  have gone : e∉changed T (insert e A) := (mem_sdiff.mp
    ((lost next).symm ▸ mem_insert_self e A : e∈T.val\changed T (insert e A))).2
  have keep {z} (hz : z∈changed T A) (ne : z≠e) : z∈changed T (insert e A) := by
    rcases mem_union.mp hz with orig|new
    · obtain ⟨zt,za⟩:=mem_sdiff.mp orig
      exact mem_union_left _ (mem_sdiff.mpr ⟨zt,fun q => (mem_insert.mp q).elim ne za⟩)
    · obtain ⟨b,hb,rfl⟩:=mem_image.mp new
      exact mem_union_right _ (mem_image_of_mem _ (mem_insert_of_mem hb))
  have diff : changed T A\changed T (insert e A) = {e} := by
    ext z
    constructor
    · intro h
      obtain ⟨o,q⟩ := mem_sdiff.mp h
      exact mem_singleton.mpr (by_contra fun ne => q (keep o ne))
    · rintro h
      obtain rfl:=mem_singleton.mp h
      exact mem_sdiff.mpr ⟨old,gone⟩
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_,Or.inl ?_⟩
  · intro eq
    have same : changed T A = changed T (insert e A) := congrArg Subtype.val eq
    exact gone (same ▸ old)
  · change (changed T A\changed T (insert e A)).card=1
    rw [diff,card_singleton]

theorem state_walk {n : ℕ} (hn : 2≤n) {T : Tri n} (A : Finset (Diag n)) (ha : clean T A) :
    ∃p : (assoc n).Walk T (state hn T A ha), p.length=A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have start : state hn T ∅ ha = T := by
      apply Subtype.ext
      simp [state,changed]
    rw [start]
    exact ⟨.nil,rfl⟩
  | @insert e A fresh ih =>
    have hA := clean_mono ha (subset_insert e A)
    obtain ⟨p,lp⟩:=ih hA
    exact ⟨p.concat (state_adj hn hA fresh ha),by
      rw [SimpleGraph.Walk.length_concat,lp,card_insert_of_notMem fresh]⟩

theorem state_reachable {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)} (ha : clean T A) :
    (assoc n).Reachable T (state hn T A ha) := ⟨(state_walk hn A ha).choose⟩

theorem state_dist {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)} (ha : clean T A) :
    (assoc n).dist T (state hn T A ha) = A.card := by
  obtain ⟨p,len⟩:=state_walk hn A ha
  refine le_antisymm (len ▸ (assoc n).dist_le p) ?_
  have low:=AssocMarked.deleted_le_dist hn (state_reachable hn ha)
  change (T.val\changed T A).card ≤ _ at low
  simpa only [lost ha] using low

noncomputable def extendable {n : ℕ} (T : Tri n) (A : Finset (Diag n)) : Finset (Diag n) :=
  (T.val\A).filter (fun e => ∀a∈A,¬Crosses (replacement T a) (replacement T e))

theorem extendable_spec {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (ha : clean T A)
    {e : Diag n} (h : e∈extendable T A) : e∈T.val\A ∧ clean T (insert e A) := by
  obtain ⟨fresh,ok⟩:=mem_filter.mp h
  refine ⟨fresh,insert_subset (mem_sdiff.mp fresh).1 ha.1,?_⟩
  intro a ah b bh
  rcases mem_insert.mp ah with rfl|oldA <;> rcases mem_insert.mp bh with rfl|oldB
  · simp [Crosses]
  · exact fun cross => ok _ oldB cross.symm
  · exact ok _ oldA
  · exact ha.2 _ oldA _ oldB

theorem extendable_budget {n : ℕ} {T : Tri n} {A : Finset (Diag n)} (ha : clean T A) :
    T.val.card ≤ (extendable T A).card+5*A.card := by
  classical
  let bad a := T.val.filter fun b => Crosses (replacement T a) (replacement T b)
  have cover : T.val ⊆ extendable T A ∪ (A ∪ A.biUnion bad) := by
    intro e et
    by_cases ea : e∈A
    · exact mem_union_right _ (mem_union_left _ ea)
    by_cases allclear : ∀a∈A,¬Crosses (replacement T a) (replacement T e)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨et,ea⟩,allclear⟩)
    push Not at allclear
    obtain ⟨a,aa,hit⟩:=allclear
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨a,aa,mem_filter.mpr ⟨et,hit⟩⟩))
  have size := (card_le_card cover).trans (card_union_le _ _)
  have size' := card_union_le A (A.biUnion bad)
  have bound := card_biUnion_le_card_mul A bad 4 fun a aa =>
    conflict_degree T (replacement T) (exclusive T) a (ha.1 aa)
  omega

theorem insert_state_inj {n : ℕ} (hn : 2≤n) {T : Tri n} {A : Finset (Diag n)}
    (ha : clean T A) {a b : Diag n} (aa : a∈extendable T A) (bb : b∈extendable T A)
    (eq : state hn T (insert a A) (extendable_spec ha aa).2 =
      state hn T (insert b A) (extendable_spec ha bb).2) : a=b := by
  have eqs:=state_inj eq
  have hit : a∈insert b A := eqs ▸ mem_insert_self a A
  exact (mem_insert.mp hit).resolve_right (mem_sdiff.mp (extendable_spec ha aa).1).2

end AssocFar
#print axioms AssocFar.state_adj
#print axioms AssocFar.state_reachable
#print axioms AssocFar.state_dist
#print axioms AssocFar.extendable_budget
#print axioms AssocFar.insert_state_inj
