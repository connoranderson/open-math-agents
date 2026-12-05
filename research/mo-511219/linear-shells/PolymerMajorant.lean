import PolymerTraces
import LinearShellConstants
import LinearSeriesMass

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar LinearShell
noncomputable section
namespace PolygonPolymer

def layerWeight : ℕ→ℝ
  | 0 => 0
  | 1 => radius*factor^4
  | j+2 => 2*4^(j+1)*radius^(j+2)*factor^(3*(j+2)+1)

private theorem layer_nonneg (j : ℕ) : 0≤layerWeight j := by
  cases j with
  | zero => rfl
  | succ j => cases j <;> simp only [layerWeight] <;> positivity

theorem anchored_majorant {n} (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n)
    (cost : Finset (Diag n)→ℝ) (cap : ∀C∈anchored T U x,cost C≤layerWeight C.card) :
    ∑C∈anchored T U x,cost C≤delta := by
  classical
  let A:=anchored T U x
  have fits (C) (hc : C∈A) : C.card∈range (U.card+2) := by
    have le:=card_le_card (mem_powerset.mp (mem_filter.mp hc).1)
    exact mem_range.mpr (by omega)
  have total : ∑C∈A,cost C≤∑j∈range (U.card+2),(16:ℝ)^(j-1)*layerWeight j := by
    rw [←sum_fiberwise_of_maps_to fits cost]
    apply sum_le_sum
    intro j _
    let B:=A.filter (fun C=>C.card=j)
    calc
      _ ≤ ∑_C∈B,layerWeight j := by
        apply sum_le_sum
        intro C h
        obtain ⟨ca,sz⟩:=mem_filter.mp h
        simpa only [sz] using cap C ca
      _ = (B.card:ℝ)*layerWeight j := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (layer_nonneg _)
        exact_mod_cast anchored_card T U sub x j
  apply total.trans
  rw [sum_range_succ',sum_range_succ']
  simpa only [layerWeight,Nat.add_sub_cancel,Nat.zero_sub,Nat.sub_self,pow_zero,one_mul,mul_zero,add_zero,
    mul_assoc,add_comm,zero_add,Nat.add_sub_cancel_left] using deletion_constant U.card

theorem mass_finset_sum {ι : Type*} (s : Finset ι) (f : ι→Series) (M : ℕ) :
    mass radius M (∑i∈s,f i)≤∑i∈s,mass radius M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [sum_insert fresh,sum_insert fresh]
    exact (mass_add_le (by norm_num) M _ _).trans (add_le_add le_rfl ih)

end PolygonPolymer
#print axioms PolygonPolymer.anchored_majorant
