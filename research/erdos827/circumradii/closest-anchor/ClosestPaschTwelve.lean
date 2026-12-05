import ClosestPaschBoxes

/-! The anchored rectangular-conic case can contain twelve points in general
position and still have no rainbow five. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii RectangularCircumradii.Pasch12
noncomputable section
namespace ClosestPasch
open Classical

def site (x : Fin 6→ℝ) (i : Fin 12) := point (parameter x i)
def above : Finset (Fin 12) := {3,4,6,9,11}
private def below : Finset (Fin 12) := {2,5,7,8,10}
theorem split_checked : ∀i : Fin 12,
    (i∈above → upper i 0<lower i 1) ∧ (i∉above → upper i 1≤lower i 0) ∧
    (i∈below → upper i 1<lower i 0) ∧ (i∉below → upper i 0≤lower i 1) := by decide +kernel

private theorem zero_or_one {i : Fin 12} (m : mag i=0) : i=0 ∨ i=1 := by
  have e : i.val/2=0 := congrArg Fin.val m
  have v : i.val=0 ∨ i.val=1 := by omega
  exact v.elim (fun h=>Or.inl (Fin.ext h)) (fun h=>Or.inr (Fin.ext h))

private theorem side_counts {x : Fin 6→ℝ} (bx : Box x) (inj : Function.Injective (site x)) :
    ((points x).filter (fun z=>z 0<z 1)).card=5 ∧ ((points x).filter (fun z=>z 1<z 0)).card=5 := by
  have order (i : Fin 12) :
      (site x i 0<site x i 1 ↔ i∈above) ∧ (site x i 1<site x i 0 ↔ i∈below) := by
    obtain ⟨al,ah⟩:=site_bounds bx i 0
    obtain ⟨bl,bh⟩:=site_bounds bx i 1
    obtain ⟨a,b,c,d⟩:=split_checked i
    unfold site
    constructor
    · by_cases h : i∈above
      · have z : (upper i 0:ℝ)<lower i 1 := by exact_mod_cast a h
        exact ⟨fun _=>h,fun _=>by linarith⟩
      · have z : (upper i 1:ℝ)≤lower i 0 := by exact_mod_cast b h
        exact ⟨fun h'=>by linarith,fun f=>(h f).elim⟩
    · by_cases h : i∈below
      · have z : (upper i 1:ℝ)<lower i 0 := by exact_mod_cast c h
        exact ⟨fun _=>h,fun _=>by linarith⟩
      · have z : (upper i 0:ℝ)≤lower i 1 := by exact_mod_cast d h
        exact ⟨fun h'=>by linarith,fun f=>(h f).elim⟩
  have count (P : Plane→Prop) (S : Finset (Fin 12)) (agree : ∀i,P (site x i) ↔ i∈S) :
      ((points x).filter P).card=S.card := by
    have sets : (points x).filter P=S.image (site x) := by
      ext z
      constructor
      · intro h
        obtain ⟨hz,hp⟩:=mem_filter.mp h
        obtain ⟨i,_,rfl⟩:=mem_image.mp hz
        exact mem_image.mpr ⟨i,(agree i).mp hp,rfl⟩
      · intro h
        obtain ⟨i,hi,rfl⟩:=mem_image.mp h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(agree i).mpr hi⟩
    rw [sets,card_image_of_injective _ inj]
  rw [count _ above (fun i=>(order i).1),count _ below (fun i=>(order i).2)]
  decide +kernel

private theorem norm_bound {d e : ℝ} (ne : 0≤e) (hd : d^2=8) (he : 9≤e^2) : d<e := by
  nlinarith

def Anchored (X : Finset Plane) : Prop := X.card=12 ∧ InGeneralPosition (X:Set Plane) ∧
    point (-1)∈X ∧ point 1∈X ∧
    (∀p∈X,∀q∈X,p≠q → ({p,q}:Finset Plane)≠{point (-1),point 1} →
        dist (point (-1)) (point 1)<dist p q) ∧
    (X.filter (fun z=>z 0<z 1)).card=5 ∧ (X.filter (fun z=>z 1<z 0)).card=5 ∧
    (∀z∈X,z 0*z 1=1) ∧
    ∀Y⊆X,Y.card=5 → ¬HasDistinctCircumradii Y

set_option maxHeartbeats 600000 in
theorem anchored_witness : ∃x : Fin 6→ℝ, Box x ∧ Anchored (points x) := by
  obtain ⟨x,bx,p,q,r⟩:=exists_box
  obtain ⟨pos,inj,prod⟩:=of_box bx
  have zero : x 0=1 := by
    have b:=bx 0
    norm_num [lo,hi] at b
    linarith
  have first : site x 0=point (-1) := by
    change point (-Real.sqrt (x 0))=_
    rw [zero,Real.sqrt_one]
  have second : site x 1=point 1 := by
    change point (Real.sqrt (x 0))=_
    rw [zero,Real.sqrt_one]
  have member (i : Fin 12) : site x i∈points x := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have inject : Function.Injective (site x) := point_injective.comp (parameter_injective x pos inj)
  obtain ⟨up,down⟩:=side_counts bx inject
  refine ⟨x,bx,cardinal x pos inj,general x pos prod,first ▸ member 0,second ▸ member 1,?_,
    up,down,?_,bad x pos p q r⟩
  · intro a ha b hb ne diff
    obtain ⟨i,_,rfl⟩:=mem_image.mp ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp hb
    have other : mag i≠0 ∨ mag j≠0 := by
      by_contra! both
      rcases zero_or_one both.1 with rfl|rfl <;> rcases zero_or_one both.2 with rfl|rfl
      · exact ne rfl
      · apply diff
        change {site x 0,site x 1}=_
        rw [first,second]
      · apply diff
        change {site x 1,site x 0}=_
        rw [first,second,Finset.pair_comm]
      · exact ne rfl
    have gap:=separated bx i j (fun eq=>ne (congrArg (site x) eq)) other
    have anchor : dist (point (-1)) (point 1)^2=8 := by
      rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
      norm_num [point,xy,Real.dist_eq]
    change dist (point (-1)) (point 1)<dist (point (parameter x i)) (point (parameter x j))
    exact norm_bound dist_nonneg anchor gap
  · intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    change parameter x i*(parameter x i)⁻¹=1
    exact mul_inv_cancel₀ (parameter_ne x pos i)

/-- The two anchors are uniquely closest. The ten remaining sites split
five and five across the anchor line, and all 792 quintets repeat a radius. -/
theorem anchored_twelve : ∃X : Finset Plane, Anchored X := by
  obtain ⟨x,_,hx⟩:=anchored_witness
  exact ⟨points x,hx⟩

end ClosestPasch
#print axioms ClosestPasch.anchored_witness
#print axioms ClosestPasch.anchored_twelve
