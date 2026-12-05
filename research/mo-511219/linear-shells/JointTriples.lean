import MinimumProfile
import ProductSplit
import LiftedTables
import TripleIndex

open Classical Finset OMA.S_mo_511219 EarDistance AssocMarked AssocFar AssocCuts
namespace PolygonShell

structure Independent {n : ℕ} (T : Tri n) (L R : Finset (Diag n)) : Prop where
  dis : Disjoint L R
  profile_mul : ∀A⊆L,∀B⊆R,profile T (A∪B)=profile T A*profile T B

namespace Independent
variable {n : ℕ} {T : Tri n} {L R : Finset (Diag n)} (ind : Independent T L R)
include ind

theorem symm : Independent T R L where
  dis := ind.dis.symm
  profile_mul A ha B hb := by rw [union_comm,ind.profile_mul _ hb _ ha,mul_comm]

theorem min_mul (hn : 2≤n) {A B : Finset (Diag n)} (ha : A⊆L) (hb : B⊆R) :
    minimum T (A∪B)=minimum T A*minimum T B :=
  minimum_product hn T (ind.dis.mono ha hb) (ind.profile_mul _ ha _ hb)

theorem clear (hn : 3≤n) (l : L⊆T.val) (r : R⊆T.val) {a b : Diag n} (ha : a∈L) (hb : b∈R) :
    ¬Crosses (replacement T a) (replacement T b) := by
  intro c
  have ab : a≠b := by rintro rfl;exact disjoint_left.mp ind.dis ha hb
  have z:=ind.min_mul (by omega : 2≤n) (singleton_subset_iff.mpr ha) (singleton_subset_iff.mpr hb)
  rw [singleton_union,min_pair (by omega) (l ha) (r hb) ab,
    if_pos ((pair_conflict_iff (l ha) (r hb) ab).mpr c),min_single hn (l ha),min_single hn (r hb)] at z
  contradiction

end Independent

def tripleRows (H q c : ℕ) : Prop :=
  (H,q,c)=(0,1,0) ∨ (H,q,c)=(1,2,0) ∨ (H,q,c)=(2,5,0) ∨
  (H,q,c)=(2,4,1) ∨ (H,q,c)=(3,3,1)

private theorem separate_triple {n : ℕ} (hn : 3≤n) {T : Tri n} {L R S : Finset (Diag n)}
    (sub : S⊆T.val) (sz : S.card=3) (ind : Independent T L R) (eq : L∪R=S)
    (one : L.card=1) (two : R.card=2) : tripleRows (h T S) (residual T S 3) (residual T S 4) := by
  obtain ⟨c,rfl⟩:=card_eq_one.mp one
  obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp two
  have l : {c}⊆T.val := subset_union_left.trans (eq ▸ sub)
  have r : {a,b}⊆T.val := subset_union_right.trans (eq ▸ sub)
  have hc:=l (mem_singleton_self c)
  have ha:=r (mem_insert_self a _)
  have hb:=r (mem_insert_of_mem (mem_singleton_self b))
  have ca : c≠a := by rintro rfl;exact disjoint_left.mp ind.dis (mem_singleton_self _) (mem_insert_self _ _)
  have cb : c≠b := by rintro rfl;exact disjoint_left.mp ind.dis (mem_singleton_self _) (mem_insert_of_mem (mem_singleton_self _))
  have noA:=ind.clear hn l r (mem_singleton_self c) (mem_insert_self a _)
  have noB:=ind.clear hn l r (mem_singleton_self c) (mem_insert_of_mem (mem_singleton_self b))
  have count:=ind.min_mul (by omega : 2≤n) (Subset.rfl) (Subset.rfl)
  rw [eq,min_single hn hc,min_pair (by omega) ha hb ab,one_mul] at count
  simp only [minimum,sz,pair_conflict_iff ha hb ab] at count
  have e : S={c,a,b} := by simpa only [singleton_union] using eq.symm
  have edge:=triple_edge_count hc ha hb ca cb ab
  change h T {c,a,b}=_ at edge
  rw [←e,if_neg noA,if_neg noB,zero_add,zero_add] at edge
  obtain ⟨v,allowed,rank⟩:=RankFour.tables hn T S sub (by omega)
  rw [sz] at allowed rank
  have q:=rank 3
  have c:=rank 4
  norm_num at q c
  have options : v=(1,0) ∨ v=(2,0) ∨ v=(3,1) ∨ v=(4,1) ∨ v=(5,0) := by
    simpa only [RankFour.allowed,mem_insert,mem_singleton] using allowed
  unfold tripleRows
  by_cases hit : Crosses (replacement T a) (replacement T b)
  · simp only [if_pos hit] at count edge
    exact Or.inr (Or.inl (by rcases options with o|o|o|o|o <;> subst v <;> simp_all))
  · simp only [if_neg hit] at count edge
    exact Or.inl (by rcases options with o|o|o|o|o <;> subst v <;> simp_all)

/-- Joint conflict and shell statistics for every marked triple in an arbitrary polygon. -/
theorem joint_triples {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n))
    (sub : S⊆T.val) (sz : S.card=3) : tripleRows (h T S) (residual T S 3) (residual T S 4) := by
  rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,labels,model⟩|⟨L,R,eq,dis,l,r,prod⟩
  · obtain rfl : m=6 := by omega
    rw [←labels,model.h_eq (Subset.rfl),model.residual_eq (Subset.rfl),model.residual_eq (Subset.rfl)]
    exact Or.inr (Or.inr (Hexagon.rows U))
  · have sizes:=card_union_of_disjoint dis
    rw [eq,sz] at sizes
    have :=card_pos.mpr l
    have :=card_pos.mpr r
    by_cases one : L.card=1
    · exact separate_triple hn sub sz ⟨dis,prod⟩ eq one (by omega)
    · exact separate_triple hn sub sz (Independent.symm ⟨dis,prod⟩) ((union_comm ..).trans eq) (by omega) (by omega)

end PolygonShell
#print axioms PolygonShell.joint_triples
