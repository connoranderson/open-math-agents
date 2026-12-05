import QuartetPairs
import HyperbolaPosition

/-! Circumradius equality and an exact criterion on a quartet of signed parameters. -/
open Classical Finset RectangularCircumradii EuclideanGeometry Erdos827
namespace HyperbolaQuartets

def square (t : ℝ) := t^2
noncomputable def weight (Q : Finset ℝ) := ∏ t∈Q,square t

private theorem face_on {a b c : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    OnCircleOfRadius {point a,point b,point c} (Real.sqrt (radiusSq a b c)) := by
  obtain ⟨h1,h2,h3⟩:=three_distances ha hb hc
  refine ⟨center a b c,?_⟩
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> assumption

private theorem quartet_distinct {a b c d : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (good : HasDistinctCircumradii (({a,b,c,d} : Finset ℝ).image point)) :
    square c≠square d ∧ (a*b*c*d)^2≠1 := by
  classical
  have nc : ¬(radiusSq a b c=radiusSq a b d) := by
    intro e
    have G:=good {point a,point b,point c} (by simp)
      {point a,point b,point d} (by simp)
      (by simp [point_injective.ne ab,point_injective.ne ac,point_injective.ne bc])
      (by simp [point_injective.ne ab,point_injective.ne ad,point_injective.ne bd])
    have n : ({point a,point b,point c} : Finset Plane)≠{point a,point b,point d} := by
      intro eq
      have h : point c∈({point a,point b,point d} : Finset Plane):=eq ▸ (by simp)
      simp [point_injective.ne ac.symm,point_injective.ne bc.symm,point_injective.ne cd] at h
    exact G n _ (face_on ha hb hc) (e ▸ face_on ha hb hd)
  exact not_or.mp (fun h=>nc ((shared_radius_factors ha hb hc hd).mpr h))

theorem weight_four {a b c d : ℝ}
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    weight {a,b,c,d}=(a*b*c*d)^2 := by
  simp [weight,square,ab,ac,ad,bc,bd,cd];ring

theorem rainbow_iff {Q : Finset ℝ} (q4 : Q.card=4) (nz : ∀t∈Q,t≠0) :
    HasDistinctCircumradii (Q.image point) ↔ Set.InjOn square Q ∧ weight Q≠1 := by
  classical
  constructor
  · intro good
    have any {a b c d : ℝ} (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
        (cd : c≠d) (eq : Q={a,b,c,d}) : square c≠square d ∧ weight Q≠1 := by
      subst Q
      rw [weight_four ab ac ad bc bd cd]
      exact quartet_distinct (nz _ (by simp)) (nz _ (by simp)) (nz _ (by simp)) (nz _ (by simp))
        ab ac ad bc bd cd good
    constructor
    · intro c hc d hd hs
      by_contra cd
      obtain ⟨a,b,ab,ac,ad,bc,bd,eq⟩:=complete_pair q4 hc hd cd
      exact (any ab ac ad bc bd cd eq).1 hs
    · obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩:=card_eq_four.mp q4
      exact (any ab ac ad bc bd cd eq).2
  · rintro ⟨inj,nu⟩ T ht U hu t3 u3 ne r tr ur
    have actual : (Q.image point).card=4 := (card_image_of_injective _ point_injective).trans q4
    obtain ⟨A,B,C,D,ab,ac,ad,bc,bd,cd,rfl,rfl,eq⟩:=share_pair actual ht hu t3 u3 ne
    have memq (x : Plane) (hx : x∈({A,B,C,D} : Finset Plane)) : x∈Q.image point:=eq ▸ hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp (memq A (by simp))
    obtain ⟨b,hb,rfl⟩:=mem_image.mp (memq B (by simp))
    obtain ⟨c,hc,rfl⟩:=mem_image.mp (memq C (by simp))
    obtain ⟨d,hd,rfl⟩:=mem_image.mp (memq D (by simp))
    have zz : Q={a,b,c,d} := by
      apply Finset.image_injective point_injective
      simpa using eq
    obtain ⟨o,h⟩:=tr
    obtain ⟨o',h'⟩:=ur
    have c1:=radius_formula (nz _ ha) (nz _ hb) (nz _ hc) (fun e=>ab (congrArg point e))
      (fun e=>ac (congrArg point e)) (fun e=>bc (congrArg point e)) o (h _ (by simp)) (h _ (by simp)) (h _ (by simp))
    have c2:=radius_formula (nz _ ha) (nz _ hb) (nz _ hd) (fun e=>ab (congrArg point e))
      (fun e=>ad (congrArg point e)) (fun e=>bd (congrArg point e)) o' (h' _ (by simp)) (h' _ (by simp)) (h' _ (by simp))
    rcases (shared_radius_factors (nz _ ha) (nz _ hb) (nz _ hc) (nz _ hd)).mp (c1.symm.trans c2) with same|unit
    · exact cd (congrArg point (inj hc hd same))
    · apply nu
      rw [zz,weight_four (fun e=>ab (congrArg point e)) (fun e=>ac (congrArg point e))
        (fun e=>ad (congrArg point e)) (fun e=>bc (congrArg point e))
        (fun e=>bd (congrArg point e)) (fun e=>cd (congrArg point e)),unit]

#print axioms rainbow_iff
end HyperbolaQuartets
