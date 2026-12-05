import HighQuad

/-! Eleven increasing positive numbers contain seven on which every
four-point product is strictly on the same side of one. -/
namespace RectangularCircumradii
open Finset

private theorem prod_four_lower (x : Fin 7 → ℝ) (hp : ∀ i,0<x i) (hs : StrictMono x)
    (h0 : 1<x 0*x 1*x 2*x 3) {a b c d : Fin 7} (ab : a<b) (bc : b<c) (cd : c<d) :
    1<x a*x b*x c*x d := by
  apply h0.trans_le
  have a0 : x 0≤x a := hs.monotone (by omega)
  have b1 : x 1≤x b := hs.monotone (by omega)
  have c2 : x 2≤x c := hs.monotone (by omega)
  have d3 : x 3≤x d := hs.monotone (by omega)
  have hab := mul_le_mul a0 b1 (hp 1).le (hp a).le
  have habc := mul_le_mul hab c2 (hp 2).le (mul_nonneg (hp a).le (hp b).le)
  exact mul_le_mul habc d3 (hp 3).le (mul_nonneg (mul_nonneg (hp a).le (hp b).le) (hp c).le)

theorem highQuad_of_minimum (x : Fin 7 → ℝ) (hp : ∀ i,0<x i) (hs : StrictMono x)
    (h0 : 1<x 0*x 1*x 2*x 3) : HighQuad x := by
  intro a b c d ab ac ad bc bd cd
  let S : Finset (Fin 7) := {a,b,c,d}
  have size : S.card=4 := by simp [S,ab,ac,ad,bc,bd,cd]
  let v := S.orderEmbOfFin size
  have sorted := prod_four_lower x hp hs h0 (v.strictMono (by decide : (0:Fin 4)<1))
    (v.strictMono (by decide : (1:Fin 4)<2)) (v.strictMono (by decide : (2:Fin 4)<3))
  have image : univ.image v = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact S.orderEmbOfFin_mem size i
    · rw [Finset.card_image_of_injective _ v.injective,Finset.card_univ,Fintype.card_fin,size]
  have eq : (∏ j∈S, x j) = ∏ i : Fin 4, x (v i) := by
    conv_lhs => rw [← image]
    rw [prod_image v.injective.injOn]
  simp only [Fin.prod_univ_succ,Fin.val_zero] at eq
  have equiv : x a*x b*x c*x d = x (v 0)*x (v 1)*x (v 2)*x (v 3) := by
    simpa [S,ab,ac,ad,bc,bd,cd,mul_assoc] using eq
  rwa [equiv]

def upperSeven (i : Fin 7) : Fin 11 := ⟨i.val+4,by omega⟩
def lowerReverse (i : Fin 7) : Fin 11 := ⟨6-i.val,by omega⟩

theorem eleven_split (x : Fin 11 → ℝ) (hp : ∀ i, 0<x i) (ord : StrictMono x) :
    (∃ v : Fin 7 → Fin 11, Function.Injective v ∧ StrictMono (x ∘ v) ∧ HighQuad (x ∘ v)) ∨
    (∃ v : Fin 7 → Fin 11, Function.Injective v ∧ StrictMono (fun i => (x (v i))⁻¹) ∧
      HighQuad (fun i => (x (v i))⁻¹)) := by
  have up : StrictMono upperSeven := fun i j h => by
    change i.val + 4 < j.val + 4
    omega
  have rev : StrictAnti lowerReverse := fun i j h => by
    change 6-j.val<6-i.val
    omega
  by_cases high : 1<x 4*x 5*x 6*x 7
  · left
    exact ⟨upperSeven,up.injective,ord.comp up,highQuad_of_minimum _ (fun i => hp _) (ord.comp up) high⟩
  · right
    let y (i : Fin 7) := (x (lowerReverse i))⁻¹
    have inc : StrictMono y := fun i j h =>
      (inv_lt_inv₀ (hp _) (hp _)).mpr (ord (rev h))
    refine ⟨lowerReverse,rev.injective,inc,highQuad_of_minimum y (fun i => inv_pos.mpr (hp _)) inc ?_⟩
    change 1 < (x 6)⁻¹*(x 5)⁻¹*(x 4)⁻¹*(x 3)⁻¹
    rw [← mul_inv_rev,← mul_inv_rev,← mul_inv_rev]
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    have h6 := hp 6
    apply (one_lt_inv₀ (by positivity)).mpr
    have step := mul_lt_mul_of_pos_right (ord (by decide : (3:Fin 11)<7))
      (show 0<x 4*x 5*x 6 by positivity)
    calc
      _ = x 3*(x 4*x 5*x 6) := by ring
      _ < x 7*(x 4*x 5*x 6) := step
      _ = x 4*x 5*x 6*x 7 := by ring
      _ ≤ 1 := le_of_not_gt high

end RectangularCircumradii
