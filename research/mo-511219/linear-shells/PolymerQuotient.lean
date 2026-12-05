import PolymerUnits
import PolymerMajorant

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar PolygonShell LinearShell
noncomputable section
namespace PolygonPolymer

theorem quotient_terms {n} (hn : 3≤n) (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n) :
    (↑(partitionUnit (by omega) T U*(partitionUnit (by omega) T (U.erase x))⁻¹): Series)-1 =
      ∑C∈anchored T U x,realSeries (activity T C)*
        ↑(partitionUnit (by omega) T (U\closedN T C)*(partitionUnit (by omega) T (U.erase x))⁻¹) := by
  classical
  let Z:=partitionUnit (by omega : 2≤n) T
  have split : (↑(Z U):Series)=↑(Z (U.erase x))+
      ∑C∈anchored T U x,realSeries (activity T C)*(Z (U\closedN T C):Series) := by
    simpa only [Z,partitionUnit_val,map_add,map_sum,map_mul] using congrArg realSeries (partition_delete hn T U sub x)
  change (↑(Z U *(Z (U.erase x))⁻¹):Series)-1 = ∑C∈anchored T U x, realSeries (activity T C)* ↑(Z (U\closedN T C)*(Z (U.erase x))⁻¹)
  rw [Units.val_mul,split,add_mul,Units.mul_inv,add_sub_cancel_left,Finset.sum_mul]
  apply sum_congr rfl
  intro C _
  rw [Units.val_mul,mul_assoc]

theorem neighborhood_loss {n} (T : Tri n) (U C : Finset (Diag n)) (sub : C⊆T.val) {x} (xc : x∈C)
    (con : linked T C) : U\closedN T C⊆U.erase x ∧
      ((U.erase x)\(U\closedN T C)).card≤3*C.card+1 := by
  classical
  have near : x∈closedN T C:=mem_union_left _ xc
  refine ⟨?_,?_⟩
  · intro y hy
    exact mem_erase.mpr ⟨fun eq=>(mem_sdiff.mp hy).2 (eq ▸ near),(mem_sdiff.mp hy).1⟩
  · have inc : ((U.erase x)\(U\closedN T C))⊆(closedN T C).erase x := by
      intro y hy
      obtain ⟨inside,off⟩:=mem_sdiff.mp hy
      obtain ⟨yx,yu⟩:=mem_erase.mp inside
      exact mem_erase.mpr ⟨yx,Classical.byContradiction (fun clear=>off (mem_sdiff.mpr ⟨yu,clear⟩))⟩
    have le:=card_le_card inc
    rw [card_erase_of_mem near] at le
    have bound:=closedN_card T C sub con
    omega

theorem normalized_term {n} (hn : 3≤n) (T : Tri n) (U C : Finset (Diag n)) (sub : U⊆T.val)
    (x : Diag n) (ca : C∈anchored T U x) (M : ℕ)
    (tel : ∀B⊆U.erase x,mass radius M (↑(partitionUnit (by omega) T B*
      (partitionUnit (by omega) T (U.erase x))⁻¹):Series)≤factor^((U.erase x)\B).card) :
    mass radius M (realSeries (activity T C)*
      ↑(partitionUnit (by omega) T (U\closedN T C)*(partitionUnit (by omega) T (U.erase x))⁻¹))
      ≤layerWeight C.card := by
  classical
  obtain ⟨cu,xc,con⟩:=mem_filter.mp ca
  have ct:=(mem_powerset.mp cu).trans sub
  obtain ⟨inc,lost⟩:=neighborhood_loss T U C ct xc con
  have q:= (tel _ inc).trans (pow_le_pow_right₀ (by norm_num : 1≤factor) lost)
  apply (mass_mul_le (by norm_num) M _ _).trans
  have nonneg:=mass_nonneg (by norm_num : 0≤radius) M (realSeries (activity T C))
  cases sz : C.card with
  | zero => exact (Nat.ne_of_gt (card_pos.mpr con.1) sz).elim
  | succ j =>
    cases j with
    | zero =>
      obtain ⟨a,eq⟩:=card_eq_one.mp sz
      have ha:=ct (eq.symm ▸ mem_singleton_self a)
      have act:=weighted_singleton hn T ha radius (by norm_num) M
      rw [←eq] at act
      rw [sz] at q
      exact mul_le_mul act q (mass_nonneg (by norm_num) _ _) (by norm_num)
    | succ j =>
      have act:=activity_weighted hn T C ct con radius (by norm_num) (by norm_num) M
      rw [sz] at act q
      exact mul_le_mul act q (mass_nonneg (by norm_num) _ _) (by positivity)

end PolygonPolymer
#print axioms PolygonPolymer.normalized_term
