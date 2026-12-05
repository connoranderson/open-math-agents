import ThirdShellInteger

/-! Scalar proof for three to nine original diagonals. The boxes allow arbitrary
triple corrections consistent with the exact local hexagon rows. -/
namespace AssocThird.Small
open List

def adjacent (d b : ℕ) := d-1+b
def pathCap (d b w : ℕ) :=
  min (d.choose 4) (min (if b=0 then w else 2*w) (d.choose 2-adjacent d b-w))

def test (d b w j : ℕ) : Bool := decide <|
  let a := adjacent d b
  let e : ℤ := (w:ℤ)-b+j
  let s2 : ℤ := d.choose 2 + a
  let s3 : ℤ := d.choose 3 + ((d:ℤ)-2)*a + e
  let s4 : ℤ := d.choose 4 + ((d-2).choose 2:ℤ)*a + a.choose 2 +
    ((d:ℤ)-4)*e + w - 3*b + 5*pathCap d b w
  s2*s4<s3^2

def dimension (d : ℕ) : Bool :=
  (range (((d-1)/2)+1)).all fun b =>
    (range (min (d-2+3*b) (d.choose 2-adjacent d b)+1)).all fun w =>
      (range (w+1)).all fun j => test d b w j

private theorem all_dimensions (i : Fin 10) (h : 3 ≤ i.val) : dimension i.val=true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +revert +kernel

theorem strict (d a b W F : ℕ) (E s₂ s₃ s₄ : ℤ)
    (hd : 3 ≤ d) (upper : d ≤ 9) (ha : a=d-1+b) (hb : 2*b ≤ d-1)
    (hw : W ≤ d-2+3*b)
    (pairBound : F+a+W ≤ d.choose 2) (ext : F ≤ 2*W) (chain : b=0 → F ≤ W)
    (subsetBound : F ≤ d.choose 4) (elo : (W:ℤ)-b ≤ E) (ehi : E ≤ 2*(W:ℤ)-b)
    (two : s₂=d.choose 2+(a:ℤ))
    (three : s₃=d.choose 3+((d:ℤ)-2)*a+E)
    (four : s₄ ≤ d.choose 4+((d-2).choose 2:ℤ)*a+a.choose 2+
      ((d:ℤ)-4)*E+W-3*b+5*F) : s₂*s₄<s₃^2 := by
  let j := (E-(W:ℤ)+b).toNat
  have offset : (j:ℤ)=E-W+b := Int.toNat_of_nonneg (by omega)
  have enough := all_dimensions ⟨d,by omega⟩ hd
  change dimension d=true at enough
  unfold dimension at enough
  rw [all_eq_true] at enough
  have ew := enough b (mem_range.mpr (by omega))
  rw [all_eq_true] at ew
  have aj : adjacent d b=a := ha.symm
  have rangeW : W < min (d-2+3*b) (d.choose 2-adjacent d b)+1 := by rw [aj]; omega
  have ej := ew W (mem_range.mpr rangeW)
  rw [all_eq_true] at ej
  have h := ej j (mem_range.mpr (by omega))
  have fp : F ≤ pathCap d b W := by
    unfold pathCap
    rw [aj]
    split <;> omega
  have eq : (W:ℤ)-b+j=E := by omega
  unfold test at h
  simp only [decide_eq_true_eq,aj,eq] at h
  rw [two,three]
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact four.trans (by gcongr)

end AssocThird.Small
#print axioms AssocThird.Small.strict
