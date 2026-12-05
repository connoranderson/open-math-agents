import ConvexLiftRows
import ConvexFiveDirections

/-! Plane instances of the five-vertex direction certificate inequalities. -/

open Classical Finset RectangularCircumradii EuclideanGeometry Erdos827 ErdosFourDirections
namespace ConvexFivePlane
namespace Data
noncomputable section
def model (L : Data) : ConvexFiveDirections.Model where
  x := ![L.ang 0 1, L.ang 0 2, L.ang 0 3, L.ang 0 4, L.ang 1 2, L.ang 1 3, L.ang 1 4, L.ang 2 3, L.ang 2 4, L.ang 3 4]
  p := Real.pi
  nc0 := by
    have h := L.opposite (a:=0) (b:=1) (c:=2) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 1 3 ≠ L.ang 1 2+L.ang 0 3 at h
    change L.ang 0 3+L.ang 1 2-L.ang 0 2-L.ang 1 3 ≠ 0
    exact fun e => h (by linarith only [e])
  nc1 := by
    have h := L.opposite (a:=0) (b:=2) (c:=1) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 3 ≠ L.ang 1 2+L.ang 0 3 at h
    change L.ang 0 3+L.ang 1 2-L.ang 0 1-L.ang 2 3 ≠ 0
    exact fun e => h (by linarith only [e])
  nc2 := by
    have h := L.opposite (a:=0) (b:=3) (c:=1) (d:=2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 3 ≠ L.ang 1 3+L.ang 0 2 at h
    change L.ang 0 2+L.ang 1 3-L.ang 0 1-L.ang 2 3 ≠ 0
    exact fun e => h (by linarith only [e])
  nc3 := by
    have h := L.opposite (a:=1) (b:=2) (c:=0) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 3 ≠ L.ang 0 2+L.ang 1 3 at h
    change L.ang 0 2+L.ang 1 3-L.ang 0 1-L.ang 2 3 ≠ 0
    exact fun e => h (by linarith only [e])
  nc4 := by
    have h := L.opposite (a:=1) (b:=3) (c:=0) (d:=2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 3 ≠ L.ang 0 3+L.ang 1 2 at h
    change L.ang 0 3+L.ang 1 2-L.ang 0 1-L.ang 2 3 ≠ 0
    exact fun e => h (by linarith only [e])
  nc5 := by
    have h := L.opposite (a:=2) (b:=3) (c:=0) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 1 3 ≠ L.ang 0 3+L.ang 1 2 at h
    change L.ang 0 3+L.ang 1 2-L.ang 0 2-L.ang 1 3 ≠ 0
    exact fun e => h (by linarith only [e])
  nc6 := by
    have h := L.opposite (a:=0) (b:=1) (c:=2) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 1 4 ≠ L.ang 1 2+L.ang 0 4 at h
    change L.ang 0 4+L.ang 1 2-L.ang 0 2-L.ang 1 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc7 := by
    have h := L.opposite (a:=0) (b:=2) (c:=1) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 4 ≠ L.ang 1 2+L.ang 0 4 at h
    change L.ang 0 4+L.ang 1 2-L.ang 0 1-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc8 := by
    have h := L.opposite (a:=0) (b:=4) (c:=1) (d:=2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 4 ≠ L.ang 1 4+L.ang 0 2 at h
    change L.ang 0 2+L.ang 1 4-L.ang 0 1-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc9 := by
    have h := L.opposite (a:=1) (b:=2) (c:=0) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 4 ≠ L.ang 0 2+L.ang 1 4 at h
    change L.ang 0 2+L.ang 1 4-L.ang 0 1-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc10 := by
    have h := L.opposite (a:=1) (b:=4) (c:=0) (d:=2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 2 4 ≠ L.ang 0 4+L.ang 1 2 at h
    change L.ang 0 4+L.ang 1 2-L.ang 0 1-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc11 := by
    have h := L.opposite (a:=2) (b:=4) (c:=0) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 1 4 ≠ L.ang 0 4+L.ang 1 2 at h
    change L.ang 0 4+L.ang 1 2-L.ang 0 2-L.ang 1 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc12 := by
    have h := L.opposite (a:=0) (b:=1) (c:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 3+L.ang 1 4 ≠ L.ang 1 3+L.ang 0 4 at h
    change L.ang 0 4+L.ang 1 3-L.ang 0 3-L.ang 1 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc13 := by
    have h := L.opposite (a:=0) (b:=3) (c:=1) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 3 4 ≠ L.ang 1 3+L.ang 0 4 at h
    change L.ang 0 4+L.ang 1 3-L.ang 0 1-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc14 := by
    have h := L.opposite (a:=0) (b:=4) (c:=1) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 3 4 ≠ L.ang 1 4+L.ang 0 3 at h
    change L.ang 0 3+L.ang 1 4-L.ang 0 1-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc15 := by
    have h := L.opposite (a:=1) (b:=3) (c:=0) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 3 4 ≠ L.ang 0 3+L.ang 1 4 at h
    change L.ang 0 3+L.ang 1 4-L.ang 0 1-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc16 := by
    have h := L.opposite (a:=1) (b:=4) (c:=0) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 1+L.ang 3 4 ≠ L.ang 0 4+L.ang 1 3 at h
    change L.ang 0 4+L.ang 1 3-L.ang 0 1-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc17 := by
    have h := L.opposite (a:=3) (b:=4) (c:=0) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 3+L.ang 1 4 ≠ L.ang 0 4+L.ang 1 3 at h
    change L.ang 0 4+L.ang 1 3-L.ang 0 3-L.ang 1 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc18 := by
    have h := L.opposite (a:=0) (b:=2) (c:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 3+L.ang 2 4 ≠ L.ang 2 3+L.ang 0 4 at h
    change L.ang 0 4+L.ang 2 3-L.ang 0 3-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc19 := by
    have h := L.opposite (a:=0) (b:=3) (c:=2) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 3 4 ≠ L.ang 2 3+L.ang 0 4 at h
    change L.ang 0 4+L.ang 2 3-L.ang 0 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc20 := by
    have h := L.opposite (a:=0) (b:=4) (c:=2) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 3 4 ≠ L.ang 2 4+L.ang 0 3 at h
    change L.ang 0 3+L.ang 2 4-L.ang 0 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc21 := by
    have h := L.opposite (a:=2) (b:=3) (c:=0) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 3 4 ≠ L.ang 0 3+L.ang 2 4 at h
    change L.ang 0 3+L.ang 2 4-L.ang 0 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc22 := by
    have h := L.opposite (a:=2) (b:=4) (c:=0) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 2+L.ang 3 4 ≠ L.ang 0 4+L.ang 2 3 at h
    change L.ang 0 4+L.ang 2 3-L.ang 0 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc23 := by
    have h := L.opposite (a:=3) (b:=4) (c:=0) (d:=2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 0 3+L.ang 2 4 ≠ L.ang 0 4+L.ang 2 3 at h
    change L.ang 0 4+L.ang 2 3-L.ang 0 3-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc24 := by
    have h := L.opposite (a:=1) (b:=2) (c:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 1 3+L.ang 2 4 ≠ L.ang 2 3+L.ang 1 4 at h
    change L.ang 1 4+L.ang 2 3-L.ang 1 3-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc25 := by
    have h := L.opposite (a:=1) (b:=3) (c:=2) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 1 2+L.ang 3 4 ≠ L.ang 2 3+L.ang 1 4 at h
    change L.ang 1 4+L.ang 2 3-L.ang 1 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc26 := by
    have h := L.opposite (a:=1) (b:=4) (c:=2) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 1 2+L.ang 3 4 ≠ L.ang 2 4+L.ang 1 3 at h
    change L.ang 1 3+L.ang 2 4-L.ang 1 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc27 := by
    have h := L.opposite (a:=2) (b:=3) (c:=1) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 1 2+L.ang 3 4 ≠ L.ang 1 3+L.ang 2 4 at h
    change L.ang 1 3+L.ang 2 4-L.ang 1 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc28 := by
    have h := L.opposite (a:=2) (b:=4) (c:=1) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 1 2+L.ang 3 4 ≠ L.ang 1 4+L.ang 2 3 at h
    change L.ang 1 4+L.ang 2 3-L.ang 1 2-L.ang 3 4 ≠ 0
    exact fun e => h (by linarith only [e])
  nc29 := by
    have h := L.opposite (a:=3) (b:=4) (c:=1) (d:=2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change L.ang 1 3+L.ang 2 4 ≠ L.ang 1 4+L.ang 2 3 at h
    change L.ang 1 4+L.ang 2 3-L.ang 1 3-L.ang 2 4 ≠ 0
    exact fun e => h (by linarith only [e])
  gap0 := by
    have h := (L.gap (a:=1) (b:=2) (x:=0) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 0 2-L.ang 0 1 at h
    change 0 < L.ang 0 2 - L.ang 0 1
    linarith only [h]
  gap1 := by
    have h := (L.gap (a:=0) (b:=1) (x:=2) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 1 2-L.ang 0 2 at h
    change 0 < L.ang 1 2 - L.ang 0 2
    linarith only [h]
  gap2 := by
    have h := (L.gap (a:=0) (b:=2) (x:=1) (by decide) (by decide) (by decide)).2
    change L.ang 1 2-L.ang 0 1 < Real.pi at h
    change 0 < L.ang 0 1 + Real.pi - L.ang 1 2
    linarith only [h]
  gap3 := by
    have h := (L.gap (a:=1) (b:=3) (x:=0) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 0 3-L.ang 0 1 at h
    change 0 < L.ang 0 3 - L.ang 0 1
    linarith only [h]
  gap4 := by
    have h := (L.gap (a:=0) (b:=1) (x:=3) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 1 3-L.ang 0 3 at h
    change 0 < L.ang 1 3 - L.ang 0 3
    linarith only [h]
  gap5 := by
    have h := (L.gap (a:=0) (b:=3) (x:=1) (by decide) (by decide) (by decide)).2
    change L.ang 1 3-L.ang 0 1 < Real.pi at h
    change 0 < L.ang 0 1 + Real.pi - L.ang 1 3
    linarith only [h]
  gap6 := by
    have h := (L.gap (a:=1) (b:=4) (x:=0) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 0 4-L.ang 0 1 at h
    change 0 < L.ang 0 4 - L.ang 0 1
    linarith only [h]
  gap7 := by
    have h := (L.gap (a:=0) (b:=1) (x:=4) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 1 4-L.ang 0 4 at h
    change 0 < L.ang 1 4 - L.ang 0 4
    linarith only [h]
  gap8 := by
    have h := (L.gap (a:=0) (b:=4) (x:=1) (by decide) (by decide) (by decide)).2
    change L.ang 1 4-L.ang 0 1 < Real.pi at h
    change 0 < L.ang 0 1 + Real.pi - L.ang 1 4
    linarith only [h]
  gap9 := by
    have h := (L.gap (a:=2) (b:=3) (x:=0) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 0 3-L.ang 0 2 at h
    change 0 < L.ang 0 3 - L.ang 0 2
    linarith only [h]
  gap10 := by
    have h := (L.gap (a:=0) (b:=2) (x:=3) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 2 3-L.ang 0 3 at h
    change 0 < L.ang 2 3 - L.ang 0 3
    linarith only [h]
  gap11 := by
    have h := (L.gap (a:=0) (b:=3) (x:=2) (by decide) (by decide) (by decide)).2
    change L.ang 2 3-L.ang 0 2 < Real.pi at h
    change 0 < L.ang 0 2 + Real.pi - L.ang 2 3
    linarith only [h]
  gap12 := by
    have h := (L.gap (a:=2) (b:=4) (x:=0) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 0 4-L.ang 0 2 at h
    change 0 < L.ang 0 4 - L.ang 0 2
    linarith only [h]
  gap13 := by
    have h := (L.gap (a:=0) (b:=2) (x:=4) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 2 4-L.ang 0 4 at h
    change 0 < L.ang 2 4 - L.ang 0 4
    linarith only [h]
  gap14 := by
    have h := (L.gap (a:=0) (b:=4) (x:=2) (by decide) (by decide) (by decide)).2
    change L.ang 2 4-L.ang 0 2 < Real.pi at h
    change 0 < L.ang 0 2 + Real.pi - L.ang 2 4
    linarith only [h]
  gap15 := by
    have h := (L.gap (a:=3) (b:=4) (x:=0) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 0 4-L.ang 0 3 at h
    change 0 < L.ang 0 4 - L.ang 0 3
    linarith only [h]
  gap16 := by
    have h := (L.gap (a:=0) (b:=3) (x:=4) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 3 4-L.ang 0 4 at h
    change 0 < L.ang 3 4 - L.ang 0 4
    linarith only [h]
  gap17 := by
    have h := (L.gap (a:=0) (b:=4) (x:=3) (by decide) (by decide) (by decide)).2
    change L.ang 3 4-L.ang 0 3 < Real.pi at h
    change 0 < L.ang 0 3 + Real.pi - L.ang 3 4
    linarith only [h]
  gap18 := by
    have h := (L.gap (a:=2) (b:=3) (x:=1) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 1 3-L.ang 1 2 at h
    change 0 < L.ang 1 3 - L.ang 1 2
    linarith only [h]
  gap19 := by
    have h := (L.gap (a:=1) (b:=2) (x:=3) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 2 3-L.ang 1 3 at h
    change 0 < L.ang 2 3 - L.ang 1 3
    linarith only [h]
  gap20 := by
    have h := (L.gap (a:=1) (b:=3) (x:=2) (by decide) (by decide) (by decide)).2
    change L.ang 2 3-L.ang 1 2 < Real.pi at h
    change 0 < L.ang 1 2 + Real.pi - L.ang 2 3
    linarith only [h]
  gap21 := by
    have h := (L.gap (a:=2) (b:=4) (x:=1) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 1 4-L.ang 1 2 at h
    change 0 < L.ang 1 4 - L.ang 1 2
    linarith only [h]
  gap22 := by
    have h := (L.gap (a:=1) (b:=2) (x:=4) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 2 4-L.ang 1 4 at h
    change 0 < L.ang 2 4 - L.ang 1 4
    linarith only [h]
  gap23 := by
    have h := (L.gap (a:=1) (b:=4) (x:=2) (by decide) (by decide) (by decide)).2
    change L.ang 2 4-L.ang 1 2 < Real.pi at h
    change 0 < L.ang 1 2 + Real.pi - L.ang 2 4
    linarith only [h]
  gap24 := by
    have h := (L.gap (a:=3) (b:=4) (x:=1) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 1 4-L.ang 1 3 at h
    change 0 < L.ang 1 4 - L.ang 1 3
    linarith only [h]
  gap25 := by
    have h := (L.gap (a:=1) (b:=3) (x:=4) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 3 4-L.ang 1 4 at h
    change 0 < L.ang 3 4 - L.ang 1 4
    linarith only [h]
  gap26 := by
    have h := (L.gap (a:=1) (b:=4) (x:=3) (by decide) (by decide) (by decide)).2
    change L.ang 3 4-L.ang 1 3 < Real.pi at h
    change 0 < L.ang 1 3 + Real.pi - L.ang 3 4
    linarith only [h]
  gap27 := by
    have h := (L.gap (a:=3) (b:=4) (x:=2) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 2 4-L.ang 2 3 at h
    change 0 < L.ang 2 4 - L.ang 2 3
    linarith only [h]
  gap28 := by
    have h := (L.gap (a:=2) (b:=3) (x:=4) (by decide) (by decide) (by decide)).1
    change 0 < L.ang 3 4-L.ang 2 4 at h
    change 0 < L.ang 3 4 - L.ang 2 4
    linarith only [h]
  gap29 := by
    have h := (L.gap (a:=2) (b:=4) (x:=3) (by decide) (by decide) (by decide)).2
    change L.ang 3 4-L.ang 2 3 < Real.pi at h
    change 0 < L.ang 2 3 + Real.pi - L.ang 3 4
    linarith only [h]

end
end Data
end ConvexFivePlane
#print axioms ConvexFivePlane.Data.model
