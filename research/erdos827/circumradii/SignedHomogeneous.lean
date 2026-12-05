import SignedOrder

/-! Selecting magnitudes with no unit four-product from an ordered positive sequence. -/
open Finset
namespace RectangularCircumradii.Signed

theorem nonunit_of_sorted {n : ℕ} (x : Fin n → ℝ)
    (h : ∀ a b c d, a<b → b<c → c<d → x a*x b*x c*x d≠1) : Nonunit x := by
  intro a b c d ab ac ad bc bd cd
  let S : Finset (Fin n) := {a,b,c,d}
  have size : S.card=4 := by simp [S,ab,ac,ad,bc,bd,cd]
  let v := S.orderEmbOfFin size
  have sorted := h (v 0) (v 1) (v 2) (v 3) (v.strictMono (by decide))
    (v.strictMono (by decide)) (v.strictMono (by decide))
  have image : univ.image v = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact S.orderEmbOfFin_mem size i
    · rw [card_image_of_injective _ v.injective,card_univ,Fintype.card_fin,size]
  have eq : (∏ j∈S, x j) = ∏ i : Fin 4, x (v i) := by
    conv_lhs => rw [← image]
    rw [prod_image v.injective.injOn]
  simp only [Fin.prod_univ_succ] at eq
  have equiv : x a*x b*x c*x d = x (v 0)*x (v 1)*x (v 2)*x (v 3) := by
    simpa [S,ab,ac,ad,bc,bd,cd,mul_assoc] using eq
  rwa [equiv]

theorem homogeneous_selection {r n : ℕ} (hr : 4 ≤ r) (hn : 2*r ≤ n+3)
    (x : Fin n → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∃ f : Fin r → Fin n, StrictMono f ∧ Nonunit (x ∘ f) := by
  let low (i : Fin r) : Fin n := ⟨i.val,by omega⟩
  let high (i : Fin r) : Fin n := ⟨n-r+i.val,by omega⟩
  have low_m : StrictMono low := fun _ _ h => h
  have high_m : StrictMono high := by
    intro i j h
    exact Nat.add_lt_add_left h _
  let t (i : Fin 4) : Fin n := ⟨n-r+i.val,by omega⟩
  let b (i : Fin 4) : Fin n := ⟨r-4+i.val,by omega⟩
  have gap (i : Fin 4) : b i < t i := by
    change r-4+i.val < n-r+i.val
    omega
  let top := x (t 0)*x (t 1)*x (t 2)*x (t 3)
  by_cases large : 1 < top
  · refine ⟨high,high_m,nonunit_of_sorted _ ?_⟩
    intro a b' c d ab bc cd
    apply ne_of_gt
    apply large.trans_le
    apply quartet_mono hp ord
    · change n-r+0 ≤ n-r+a.val
      omega
    · change n-r+1 ≤ n-r+b'.val
      omega
    · change n-r+2 ≤ n-r+c.val
      omega
    · change n-r+3 ≤ n-r+d.val
      omega
  · refine ⟨low,low_m,nonunit_of_sorted _ ?_⟩
    intro a b' c d ab bc cd
    apply ne_of_lt
    have lt : x (b 0)*x (b 1)*x (b 2)*x (b 3) < top := by
      have h := mul_lt_mul_of_pos_right (ord (gap 0))
        (mul_pos (mul_pos (hp (b 1)) (hp (b 2))) (hp (b 3)))
      calc
        _ = x (b 0)*(x (b 1)*x (b 2)*x (b 3)) := by ring
        _ < x (t 0)*(x (b 1)*x (b 2)*x (b 3)) := h
        _ = x (t 0)*x (b 1)*x (b 2)*x (b 3) := by ring
        _ ≤ top := quartet_mono hp ord le_rfl (gap 1).le (gap 2).le (gap 3).le
    apply lt_of_le_of_lt _ (lt_of_lt_of_le lt (not_lt.mp large))
    apply quartet_mono hp ord
    · change a.val ≤ r-4+0
      omega
    · change b'.val ≤ r-4+1
      omega
    · change c.val ≤ r-4+2
      omega
    · change d.val ≤ r-4+3
      omega

end RectangularCircumradii.Signed
