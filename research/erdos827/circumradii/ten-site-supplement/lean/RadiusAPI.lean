import PencilBound

/-! Real circumradius coloring for the unrestricted sixty-point argument.
The uniqueness and chord-cap lemmas are adapted from Mason Chambers's
Apache-licensed Erdős 827 formalization. -/
open Finset EuclideanGeometry Erdos827
namespace CircumradiusColour
/-- Three different points of the plane lie on at most one circle. -/
private theorem centre_unique {x y z c c' : ℝ²} {r r' : ℝ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
    (hx' : dist x c' = r') (hy' : dist y c' = r') (hz' : dist z c' = r') : c = c' := by
  by_contra hc
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hc hxy hx hy hz hx' hy' hz'
    with h | h
  · exact hxz h.symm
  · exact hyz h.symm

/-- A triple of points lies on circles of at most one radius. -/
theorem radius_unique {T : Finset ℝ²} (hT : #T = 3) {r r' : ℝ}
    (h : OnCircleOfRadius T r) (h' : OnCircleOfRadius T r') : r = r' := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have hx : x ∈ ({x, y, z} : Finset ℝ²) := by simp
  have hy : y ∈ ({x, y, z} : Finset ℝ²) := by simp
  have hz : z ∈ ({x, y, z} : Finset ℝ²) := by simp
  have hcc := centre_unique hxy hxz hyz (hc x hx) (hc y hy) (hc z hz) (hc' x hx) (hc' y hy)
    (hc' z hz)
  rw [← hc x hx, ← hc' x hx, hcc]

/-- A circle does not contain four different points of a set with no four concyclic points. -/
private theorem not_four_on_circle {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    {a b z w c : ℝ²} {r : ℝ} (ha : a ∈ X) (hb : b ∈ X) (hz : z ∈ X) (hw : w ∈ X)
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (hzw : z ≠ w)
    (hac : dist a c = r) (hbc : dist b c = r) (hzc : dist z c = r) (hwc : dist w c = r) :
    False := by
  classical
  refine hX (↑({a, b, z, w} : Finset ℝ²)) (Finset.coe_subset.mpr fun p hp => ?_) ?_
    ⟨c, r, fun p hp => ?_⟩
  · simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, card_insert_of_notMem, card_insert_of_notMem, card_pair hzw]
    · simp [hzb.symm, hwb.symm]
    · simp [hab, hza.symm, hwa.symm]
  · rw [Finset.mem_coe] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-- **Geometric cap.** In a set with no four concyclic points, at most two points complete a
given pair `{a, b}` to a triple on a circle of radius `r`. -/
private theorem geometric_cap {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    {a b z₁ z₂ z₃ c₁ c₂ c₃ : ℝ²} {r : ℝ} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (h₁ : z₁ ∈ X) (h₂ : z₂ ∈ X) (h₃ : z₃ ∈ X)
    (h₁a : z₁ ≠ a) (h₁b : z₁ ≠ b) (h₂a : z₂ ≠ a) (h₂b : z₂ ≠ b) (h₃a : z₃ ≠ a) (h₃b : z₃ ≠ b)
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃)
    (ha₁ : dist a c₁ = r) (hb₁ : dist b c₁ = r) (hz₁ : dist z₁ c₁ = r)
    (ha₂ : dist a c₂ = r) (hb₂ : dist b c₂ = r) (hz₂ : dist z₂ c₂ = r)
    (ha₃ : dist a c₃ = r) (hb₃ : dist b c₃ = r) (hz₃ : dist z₃ c₃ = r) : False := by
  by_cases h12 : c₁ = c₂
  · subst h12
    exact not_four_on_circle hX ha hb h₁ h₂ hab h₁a h₁b h₂a h₂b h₁₂ ha₁ hb₁ hz₁ hz₂
  · -- `c₁`, `c₂`, `c₃` are at distance `r` from both `a` and `b`, so `c₃` is `c₁` or `c₂`.
    rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab h12
        ((dist_comm c₁ a).trans ha₁) ((dist_comm c₂ a).trans ha₂) ((dist_comm c₃ a).trans ha₃)
        ((dist_comm c₁ b).trans hb₁) ((dist_comm c₂ b).trans hb₂) ((dist_comm c₃ b).trans hb₃)
      with h | h
    · subst h
      exact not_four_on_circle hX ha hb h₁ h₃ hab h₁a h₁b h₃a h₃b h₁₃ ha₃ hb₃ hz₁ hz₃
    · subst h
      exact not_four_on_circle hX ha hb h₂ h₃ hab h₂a h₂b h₃a h₃b h₂₃ ha₃ hb₃ hz₂ hz₃

open Classical in
noncomputable def rad (T : Finset ℝ²) : ℝ :=
  if h : ∃ r, OnCircleOfRadius T r then h.choose else 0

theorem on_rad {X T : Finset ℝ²} (hg : InGeneralPosition (X:Set ℝ²)) (sub : T ⊆ X)
    (card : T.card=3) : OnCircleOfRadius T (rad T) := by
  have hex := RectangularCircumradii.face_circle X hg.1 T sub card
  simpa [rad,hex] using hex.choose_spec

theorem rad_agrees {X T : Finset ℝ²} (hg : InGeneralPosition (X:Set ℝ²)) (sub : T ⊆ X)
    (card : T.card=3) {r : ℝ} (onC : OnCircleOfRadius T r) : rad T=r :=
  radius_unique card (on_rad hg sub card) onC

theorem cap {X : Finset ℝ²} (hg : InGeneralPosition (X:Set ℝ²)) :
    ∀ P⊆X, P.card=2 → ∀ r, ((X \ P).filter (fun z => rad (insert z P)=r)).card≤2 := by
  classical
  intro P hP h2 r
  by_contra! too_many
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp too_many
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
  have unpack (v : ℝ²) (hv : v ∈ (X \ {a,b}).filter fun t => rad (insert t {a,b})=r) :
      v∈X ∧ v≠a ∧ v≠b ∧ OnCircleOfRadius (insert v {a,b}) r := by
    obtain ⟨hV,eq⟩ := mem_filter.mp hv
    obtain ⟨mem,ne⟩ := mem_sdiff.mp hV
    have nv := (show v≠a ∧ v≠b by simpa using ne)
    refine ⟨mem,nv.1,nv.2,?_⟩
    rw [← eq]
    apply on_rad hg (Finset.insert_subset mem hP)
    simp [nv.1,nv.2,hab]
  obtain ⟨xX,xa,xb,c₁,h₁⟩ := unpack x hx
  obtain ⟨yX,ya,yb,c₂,h₂⟩ := unpack y hy
  obtain ⟨zX,za,zb,c₃,h₃⟩ := unpack z hz
  exact geometric_cap hg.2 (hP (by simp)) (hP (by simp)) hab xX yX zX xa xb ya yb za zb hxy hxz hyz
    (h₁ a (by simp)) (h₁ b (by simp)) (h₁ x (by simp))
    (h₂ a (by simp)) (h₂ b (by simp)) (h₂ y (by simp))
    (h₃ a (by simp)) (h₃ b (by simp)) (h₃ z (by simp))

end CircumradiusColour
#print axioms CircumradiusColour.cap
