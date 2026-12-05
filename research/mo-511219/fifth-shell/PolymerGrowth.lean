import PolymerDeletion
import Conflict

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonPolymer
noncomputable section

def neighbors {n} (T : Tri n) (a : Diag n) : Finset (Diag n) := by
  classical
  exact T.val.filter (fun b=>Crosses (replacement T a) (replacement T b))

theorem neighbor_degree {n} (T : Tri n) {a} (ha : a∈T.val) : (neighbors T a).card≤4 := by
  classical
  convert conflict_degree T (replacement T) (exclusive T) a ha using 1
  congr 1
  ext b
  simp only [neighbors,mem_filter]

theorem grow_connected {n} (T : Tri n) {C : Finset (Diag n)} (con : linked T C)
    {x} (xc : x∈C) (P : Finset (Diag n)→Prop) (base : P {x})
    (step : ∀A⊆C, x∈A → P A → ∀a∈A,∀b∈C\A,
      Crosses (replacement T a) (replacement T b) → P (insert b A)) : P C := by
  classical
  let F:=C.powerset.filter (fun A=>x∈A ∧ P A)
  have spec (A) : A∈F ↔ A⊆C ∧ x∈A ∧ P A := by simp [F]
  have first : {x}∈F:=(spec {x}).mpr ⟨singleton_subset_iff.mpr xc,mem_singleton_self _,base⟩
  obtain ⟨A,hA,maximal⟩:=F.exists_max_image card ⟨{x},first⟩
  obtain ⟨ac,xa,pa⟩:=(spec A).mp hA
  by_cases eq : A=C
  · exact eq ▸ pa
  have rem : (C\A).Nonempty:=sdiff_nonempty.mpr (fun h=>eq (Subset.antisymm ac h))
  obtain ⟨a,aa,b,hb,cross⟩:=con.2 A (C\A) ((union_comm ..).trans (sdiff_union_of_subset ac))
    disjoint_sdiff_self_right ⟨x,xa⟩ rem
  have fresh := (mem_sdiff.mp hb).2
  have good : insert b A∈F := (spec _).mpr ⟨insert_subset (mem_sdiff.mp hb).1 ac,mem_insert_of_mem xa,
    step A ac xa pa a aa b hb cross⟩
  have bound:=maximal _ good
  rw [card_insert_of_notMem fresh] at bound
  omega

theorem closed_single {n} (T : Tri n) (a : Diag n) :
    closedN T {a}=insert a (neighbors T a) := by
  classical
  ext y
  simp [closedN,neighbors]

theorem closed_insert {n} (T : Tri n) (b : Diag n) (A : Finset (Diag n)) :
    closedN T (insert b A) = closedN T A ∪ insert b (neighbors T b) := by
  classical
  ext y
  simp only [closedN,neighbors,mem_union,mem_filter,mem_insert]
  aesop

theorem closedN_card {n} (T : Tri n) (C : Finset (Diag n)) (sub : C⊆T.val) (con : linked T C) :
    (closedN T C).card≤3*C.card+2 := by
  classical
  obtain ⟨x,xc⟩:=con.1
  apply grow_connected T con xc (fun A=>(closedN T A).card≤3*A.card+2)
  · rw [closed_single,card_singleton]
    have le:=card_insert_le x (neighbors T x)
    have deg:=neighbor_degree T (sub xc)
    omega
  · intro A ac _ ih a aa b hb cross
    obtain ⟨bc,fresh⟩:=mem_sdiff.mp hb
    have at' := sub (ac aa)
    have bt := sub bc
    have aN : a∈neighbors T b := mem_filter.mpr ⟨at',cross.symm⟩
    have ain : a∈closedN T A:=mem_union_left _ aa
    have bin : b∈closedN T A:=mem_union_right _ (mem_filter.mpr ⟨bt,a,aa,cross⟩)
    have bound : closedN T (insert b A)⊆closedN T A ∪ (neighbors T b).erase a := by
      rw [closed_insert];intro z hz
      rcases mem_union.mp hz with hit|hit
      · exact mem_union_left _ hit
      · rcases mem_insert.mp hit with rfl|near
        · exact mem_union_left _ bin
        · by_cases eq : z=a
          · exact mem_union_left _ (eq ▸ ain)
          · exact mem_union_right _ (mem_erase.mpr ⟨eq,near⟩)
    have le:=(card_le_card bound).trans (card_union_le ..)
    rw [card_erase_of_mem aN] at le
    have degree:=neighbor_degree T bt
    rw [card_insert_of_notMem fresh]
    omega

end
end PolygonPolymer
#print axioms PolygonPolymer.closedN_card
