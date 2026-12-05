import ClosestPaschTwelve

/-! The five third sites on one side of the closest chord have distinct
chord radii. Completing each pair of third sites with either anchor gives
the same circumradius, as in the closest-pair reduction. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii RectangularCircumradii.Pasch12
noncomputable section
namespace ClosestPasch
open Classical

private theorem tri_on {a b c : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    OnCircleOfRadius {point a,point b,point c} (Real.sqrt (radiusSq a b c)) := by
  obtain ⟨ka,kb,kc⟩:=three_distances ha hb hc
  refine ⟨center a b c,?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

theorem opposite_anchors {a b : ℝ} (ha : a≠0) (hb : b≠0) : ∃r,
    OnCircleOfRadius {point a,point b,point (-1)} r ∧ OnCircleOfRadius {point a,point b,point 1} r := by
  have eq:=(shared_radius_factors (a:=a) (b:=b) (c:=(-1)) (d:=1) ha hb (by norm_num) (by norm_num)).mpr
    (Or.inl (by norm_num))
  exact ⟨_,tri_on ha hb (by norm_num),eq.symm ▸ tri_on ha hb (by norm_num : (1:ℝ)≠0)⟩

private def hl (a : Fin 6) := lo a+(hi a)⁻¹
private def hh (a : Fin 6) := hi a+(lo a)⁻¹
private theorem different_h : ∀a b,a≠b → hh a<hl b ∨ hh b<hl a := by decide +kernel
private theorem sides_inj : ∀i∈above,∀j∈above,i≠j → mag i≠mag j := by decide +kernel

private theorem h_order {x : Fin 6→ℝ} (bx : Box x) {a b : Fin 6} (ne : a≠b) : h (x a)≠h (x b) := by
  have bound (i : Fin 6) : (hl i:ℝ)≤h (x i) ∧ h (x i)≤(hh i:ℝ) := by
    have l : (0:ℝ)<lo i := by exact_mod_cast (by decide +kernel : ∀i,0<lo i) i
    obtain ⟨lb,ub⟩:=bx i
    have x0:=l.trans_le lb
    simp only [hl,hh,Rat.cast_add,Rat.cast_inv,h,one_div]
    exact ⟨add_le_add lb (inv_anti₀ x0 ub),add_le_add ub (inv_anti₀ l lb)⟩
  rcases different_h a b ne with h|h
  · have z : (hh a:ℝ)<hl b := by exact_mod_cast h
    exact (lt_of_le_of_lt (bound a).2 (lt_of_lt_of_le z (bound b).1)).ne
  · have z : (hh b:ℝ)<hl a := by exact_mod_cast h
    exact (lt_of_le_of_lt (bound b).2 (lt_of_lt_of_le z (bound a).1)).ne.symm

theorem one_side_witnesses {x : Fin 6→ℝ} (bx : Box x) : ∃S⊆points x, S.card=5 ∧
    (∀u∈S,u 0<u 1) ∧ ∀u∈S,∀v∈S,u≠v →
      (∃r,OnCircleOfRadius {u,v,point (-1)} r ∧ OnCircleOfRadius {u,v,point 1} r) ∧
      ∀r,OnCircleOfRadius {point (-1),point 1,u} r → ¬OnCircleOfRadius {point (-1),point 1,v} r := by
  obtain ⟨pos,inj,_⟩:=of_box bx
  have emb : Function.Injective (site x) := point_injective.comp (parameter_injective x pos inj)
  have side (i : Fin 12) (hi : i∈above) : site x i 0<site x i 1 := by
    have z : (upper i 0:ℝ)<lower i 1 := by exact_mod_cast (split_checked i).1 hi
    exact lt_of_le_of_lt (site_bounds bx i 0).2 (lt_of_lt_of_le z (site_bounds bx i 1).1)
  have none (i : Fin 12) (hi : i∈above) : (-1:ℝ)≠parameter x i ∧ (1:ℝ)≠parameter x i := by
    have z:=side i hi
    change point (parameter x i) 0<point (parameter x i) 1 at z
    constructor <;> intro eq <;> rw [←eq] at z <;> norm_num [point,xy] at z
  refine ⟨above.image (site x),?_,?_,?_,?_⟩
  · rintro _ hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  · rw [card_image_of_injective _ emb]
    decide +kernel
  · intro z hz
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    exact side i hi
  · intro u hu v hv ne
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    refine ⟨opposite_anchors (parameter_ne x pos i) (parameter_ne x pos j),?_⟩
    intro r hr hs
    have get (k : Fin 12) (hk : k∈above) (onC : OnCircleOfRadius {point (-1),point 1,site x k} r) :
        4*r^2=2*h (x (mag k))+4 := by
      obtain ⟨o,ho⟩:=onC
      have eq:=radius_sq_eq_F (a:=(-1)) (b:=1) (c:=parameter x k) (by norm_num) (by norm_num)
        (parameter_ne x pos k) (by norm_num) (none k hk).1 (none k hk).2 o
        (ho _ (by simp)) (ho _ (by simp)) (ho _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
      simp [F,h,parameter_sq x pos,one_div] at eq
      unfold h
      rw [one_div]
      linarith only [eq]
    exact h_order bx (sides_inj i hi j hj (fun e=>ne (congrArg (site x) e))) (by linarith only [get i hi hr,get j hj hs])

theorem closest_pair_example : ∃X : Finset Plane, Anchored X ∧ ∃S⊆X, S.card=5 ∧
    (∀u∈S,u 0<u 1) ∧ ∀u∈S,∀v∈S,u≠v →
      (∃r,OnCircleOfRadius {u,v,point (-1)} r ∧ OnCircleOfRadius {u,v,point 1} r) ∧
      ∀r,OnCircleOfRadius {point (-1),point 1,u} r → ¬OnCircleOfRadius {point (-1),point 1,v} r := by
  obtain ⟨x,bx,hx⟩:=anchored_witness
  exact ⟨points x,hx,one_side_witnesses bx⟩

end ClosestPasch
#print axioms ClosestPasch.closest_pair_example
#print axioms ClosestPasch.one_side_witnesses
