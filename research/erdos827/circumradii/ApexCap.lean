import NormalizedCycles

/-! A single parallelogram supports at most twenty cycle apices in a set
with no five points of pairwise distinct circumradii. -/
namespace RectangularCircumradii
open Erdos827 EuclideanGeometry

theorem normalize_diagonal (a b : Plane) (ne : a≠b) :
    ∃ (e : Plane ≃ Plane) (k : ℝ), 0<k ∧
      (∀ x y, dist (e x) (e y)=k*dist x y) ∧ e a=leftPt ∧ e b=rightPt ∧
      ∀ p q, p+q=a+b → e q= -e p := by
  let m : ℂ := 2/(toComplex b-toComplex a)
  let c : ℂ := -1-m*toComplex a
  have den : toComplex b-toComplex a≠0 := sub_ne_zero.mpr (toComplex.injective.ne ne.symm)
  have hm : m≠0 := div_ne_zero (by norm_num) den
  have mult : m*(toComplex b-toComplex a)=2 := div_mul_cancel₀ _ den
  let e := simMap m c hm
  have ez (x : Plane) : toComplex (e x)=m*toComplex x+c :=
    LinearIsometryEquiv.symm_apply_apply _ _
  have ml : toComplex leftPt=(-1:ℂ) := by
    apply Complex.ext <;> norm_num [leftPt,xy]
  have mr : toComplex rightPt=(1:ℂ) := by
    apply Complex.ext <;> norm_num [rightPt,xy]
  refine ⟨e,‖m‖,norm_pos_iff.mpr hm,sim_scale _ _ _,?_,?_,?_⟩
  · apply toComplex.injective
    rw [ez,ml]; dsimp [c]; ring
  · apply toComplex.injective
    rw [ez,mr]
    change m*toComplex b+(-1-m*toComplex a)=1
    linear_combination mult
  · intro p q eq
    have v := congrArg toComplex eq
    simp only [map_add] at v
    apply toComplex.injective
    rw [map_neg,ez,ez]
    change m*toComplex q+(-1-m*toComplex a) = -(m*toComplex p+(-1-m*toComplex a))
    linear_combination m*v+mult

theorem circle_image_three (e : Plane ≃ Plane) (k : ℝ) (sc : ∀ x y, dist (e x) (e y)=k*dist x y)
    (a b c : Plane) (r : ℝ) (h : OnCircleOfRadius {a,b,c} r) :
    OnCircleOfRadius {e a,e b,e c} (k*r) := by
  classical
  obtain ⟨o,ho⟩ := h
  refine ⟨e o,?_⟩
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> rw [sc,ho _ (by simp)]

theorem apex_bound (X A : Finset Plane) (q : Fin 4 → Plane)
    (gp : InGeneralPosition (X:Set Plane)) (aX : A⊆X) (qX : ∀ i, q i∈X)
    (qi : Function.Injective q) (diag : q 0+q 2=q 1+q 3)
    (apart : ∀ a∈A, ∀ i, a ≠ q i)
    (witness : ∀ a∈A, ∃ r, OnCircleOfRadius {a,q 1,q 0} r ∧ OnCircleOfRadius {a,q 1,q 2} r)
    (bad : ¬ ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y) : A.card≤20 := by
  classical
  by_contra! big
  obtain ⟨e,k,hk,sc,el,er,neg⟩ := normalize_diagonal (q 0) (q 2) (qi.ne (by decide))
  have em : e (q 3)= -e (q 1) := neg _ _ diag.symm
  have qmem (i : Fin 4) := Finset.mem_image_of_mem e (qX i)
  have neq {i j : Fin 4} (h : i≠j) : e (q i)≠e (q j) := (e.injective.comp qi).ne h
  have points : ({leftPt,rightPt,e (q 1),-e (q 1)}:Finset Plane).card=4 := by
    rw [←el,←er,←em]
    simp [neq (by decide : (0:Fin 4)≠2),neq (by decide : (0:Fin 4)≠1),
      neq (by decide : (0:Fin 4)≠3),neq (by decide : (2:Fin 4)≠1),neq (by decide : (2:Fin 4)≠3),
      neq (by decide : (1:Fin 4)≠3)]
  have disj : Disjoint (A.image e) {leftPt,rightPt,e (q 1),-e (q 1)} := by
    rw [←el,←er,←em]
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with h|h|h|h <;> exact apart a ha _ (e.injective h)
  apply bad
  apply five_in_preimage e k sc X
  apply normalized_figure (X.image e) (A.image e) (e (q 1)) (general_image X gp e k hk.ne' sc)
      (Finset.image_subset_image aX) (el ▸ qmem 0) (er ▸ qmem 2) (qmem 1) (em ▸ qmem 3)
      (el ▸ neq (by decide : (1:Fin 4)≠0)) (er ▸ neq (by decide : (1:Fin 4)≠2)) points disj
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r,h₁,h₂⟩ := witness _ ha
    exact ⟨k*r,el ▸ circle_image_three e k sc _ _ _ r h₁,er ▸ circle_image_three e k sc _ _ _ r h₂⟩
  · rwa [Finset.card_image_of_injective _ e.injective]

end RectangularCircumradii
