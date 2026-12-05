import JohnsonDefs
open Finset
namespace JohnsonNine

private theorem one_lower {F : Finset (Finset (Fin 9))} (hd : downward F) {T : Finset (Fin 9)}
    (hT : T∈F) {x y : Fin 9} (hxy : x.val+1=y.val) (hy : y∈T) (hx : x∉T) :
    insert x (T.erase y) ∈ F := by
  let i : Fin 8 := ⟨x.val,by omega⟩
  have h1 : i.succ=y := Fin.ext (by simp [i,hxy])
  have h2 : i.castSucc=x := Fin.ext rfl
  simpa only [h1,h2] using hd T hT i (h1 ▸ hy) (h2 ▸ hx)

/-- Closure under adjacent shifts implies closure under replacing any element by a smaller one. -/
theorem lower_any {F : Finset (Finset (Fin 9))} (hd : downward F) {T : Finset (Fin 9)}
    (hT : T∈F) {x y : Fin 9} (hxy : x<y) (hy : y∈T) (hx : x∉T) :
    insert x (T.erase y)∈F := by
  generalize hg : y.val = n at *
  induction n using Nat.strong_induction_on generalizing x y T with
  | h n ih =>
    by_cases hadj : x.val+1=y.val
    · exact one_lower hd hT hadj hy hx
    let z : Fin 9 := ⟨y.val-1,by omega⟩
    have kdy : z.val+1=y.val := by dsimp [z];omega
    have kxz : x<z := by change x.val<y.val-1;omega
    have ky : z≠y := by intro e;have := congrArg Fin.val e;omega
    have kx : x≠z := kxz.ne
    have kxy := hxy.ne
    have zlt : z.val<n := by omega
    by_cases hz : z∈T
    · have low := ih z.val zlt hT kxz hz hx rfl
      have hys : y∈insert x (T.erase z) := mem_insert_of_mem (mem_erase.mpr ⟨ky.symm,hy⟩)
      have hzs : z∉insert x (T.erase z) := by simp [kx.symm]
      have both := one_lower hd low kdy hys hzs
      have eq : insert z ((insert x (T.erase z)).erase y) = insert x (T.erase y) := by
        ext i
        simp only [mem_insert,mem_erase]
        grind
      exact eq ▸ both
    · have low := one_lower hd hT kdy hy hz
      have hxs : x∉insert z (T.erase y) := by simp [kx,hx]
      have both := ih z.val zlt low kxz (mem_insert_self ..) hxs rfl
      have eq : insert x ((insert z (T.erase y)).erase z) = insert x (T.erase y) := by
        rw [erase_insert (by simp [hz])]
      exact eq ▸ both

end JohnsonNine
