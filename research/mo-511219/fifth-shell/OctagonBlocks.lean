import OctagonData
namespace PolygonShell.Octagon

def block (i : Fin 11) (j : Fin 12) : Fin 132 := ⟨12*i.val+j.val,by have:=i.isLt;have:=j.isLt;omega⟩
theorem cover (P : Fin 132→Prop) (h : ∀i j,P (block i j)) (v : Fin 132) : P v := by
  have small:=v.isLt
  let i : Fin 11:=⟨v.val/12,by omega⟩
  let j : Fin 12:=⟨v.val%12,Nat.mod_lt _ (by decide)⟩
  have eq : block i j=v := Fin.ext (by dsimp [block,i,j];omega)
  exact eq ▸ h i j

end PolygonShell.Octagon
