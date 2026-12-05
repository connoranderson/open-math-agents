import SixthRankExpansion
open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonShell.Sixth
open PolygonShell.Fifth

def blocks {α : Type*} [DecidableEq α] (r : ℕ) (u v : Finset α→ℤ) (S : Finset α) : ℤ :=
  ∑A∈S.powersetCard r,u A*v (S\A)

/-- Six times the leading connected coefficient. The last convolution counts
each unordered perfect matching six times. -/
def six {α : Type*} [DecidableEq α] (w : Finset α→ℤ) (S : Finset α) : ℤ :=
  6*w S-6*blocks 2 w w S-3*blocks 3 w w S+2*blocks 2 w (blocks 2 w w) S

def fiveDelay {α : Type*} [DecidableEq α] (w v : Finset α→ℤ) (S : Finset α) : ℤ :=
  v S-blocks 2 w v S

theorem blocks_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    {S : Finset α} {w v : Finset α→ℤ} {w' v' : Finset β→ℤ}
    (hw : ∀A⊆S,w' (A.map f)=w A) (hv : ∀A⊆S,v' (A.map f)=v A) (r) :
    blocks r w' v' (S.map f)=blocks r w v S := by
  unfold blocks
  rw [powersetCard_map,sum_map]
  apply sum_congr rfl
  intro A ha
  change w' (A.map f)*v' ((S.map f)\(A.map f))=_
  rw [hw _ (mem_powersetCard.mp ha).1,←Finset.map_sdiff,hv _ sdiff_subset]

theorem six_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    {S : Finset α} {w : Finset α→ℤ} {w' : Finset β→ℤ}
    (hw : ∀A⊆S,w' (A.map f)=w A) : six w' (S.map f)=six w S := by
  unfold six
  rw [hw S Subset.rfl,blocks_map f hw hw 2,blocks_map f hw hw 3,blocks_map f hw
    (fun A hA=>blocks_map f (fun P hP=>hw P (hP.trans hA)) (fun P hP=>hw P (hP.trans hA)) 2) 2]

theorem fiveDelay_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    {S : Finset α} {w v : Finset α→ℤ} {w' v' : Finset β→ℤ}
    (hw : ∀A⊆S,w' (A.map f)=w A) (hv : ∀A⊆S,v' (A.map f)=v A) :
    fiveDelay w' v' (S.map f)=fiveDelay w v S := by
  rw [fiveDelay,hv S Subset.rfl,blocks_map f hw hv 2,fiveDelay]

theorem min_six_decomposition {α : Type*} [DecidableEq α] (w : Finset α→ℤ) (S : Finset α) :
    6*w S = six w S+6*blocks 2 w w S+3*blocks 3 w w S-2*blocks 2 w (blocks 2 w w) S := by
  unfold six;ring

theorem delay_five_decomposition {α : Type*} [DecidableEq α] (w v : Finset α→ℤ) (S : Finset α) :
    v S = fiveDelay w v S+blocks 2 w v S := by unfold fiveDelay;ring

end PolygonShell.Sixth
#print axioms PolygonShell.Sixth.six_map
