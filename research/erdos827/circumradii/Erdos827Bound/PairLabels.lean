import Erdos827Bound.Magnitude
/-! Complete labels with fibers of size at most two to a partition into pairs. -/
open Finset
namespace MagnitudeCounting
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem choose_block {X : Finset α} {g : α → κ} (cap : FiberCap g X) (size : 2≤X.card) :
    ∃x∈X, ∃y∈X, x≠y ∧
      ∀z∈X,z≠x → z≠y → g z≠g x ∧ g z≠g y := by
  classical
  by_cases hi : Set.InjOn g (↑X:Set α)
  · obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (by omega : 1<X.card)
    exact ⟨x,hx,y,hy,ne,fun z hz nx ny => ⟨fun h => nx (hi hz hx h),fun h => ny (hi hz hy h)⟩⟩
  · simp only [Set.InjOn] at hi
    push Not at hi
    obtain ⟨x,hx,y,hy,eq,ne⟩ := hi
    refine ⟨x,hx,y,hy,ne,?_⟩
    intro z hz nx ny
    have notEqual : g z≠g x := by
      intro et
      have sub : ({z,x,y}:Finset α) ⊆ X.filter (fun t => g t=g x) := by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl|rfl
        · exact mem_filter.mpr ⟨hz,et⟩
        · exact mem_filter.mpr ⟨hx,rfl⟩
        · exact mem_filter.mpr ⟨hy,eq.symm⟩
      have le := (card_le_card sub).trans (cap _)
      simp [nx,ny,ne] at le
    exact ⟨notEqual,eq ▸ notEqual⟩

/-- Equal original labels stay in the same pair. Distinct pairs therefore give distinct labels. -/
theorem pair_labels {g : α → κ} {X : Finset α} (cap : FiberCap g X) {n : ℕ}
    (size : X.card=2*n) :
    ∃ f : α → ℕ, FiberCap f X ∧ (X.image f).card=n ∧
      ∀x∈X,∀y∈X,g x=g y → f x=f y := by
  classical
  induction n generalizing X with
  | zero =>
    have e : X=∅ := card_eq_zero.mp (by omega)
    subst X
    exact ⟨fun _ => 0,by simp [FiberCap],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,y,hy,ne,apart⟩ := choose_block cap (by omega)
    let B : Finset α := {x,y}
    let Z := X\B
    have hsub : B⊆X := insert_subset hx (singleton_subset_iff.mpr hy)
    have cardB : B.card=2 := card_pair ne
    have cardZ : Z.card=2*n := by
      rw [show Z=X\B from rfl,card_sdiff_of_subset hsub,size,cardB];omega
    have zcap : FiberCap g Z := fun r => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (cap r)
    obtain ⟨f,hf,labels,coarse⟩ := ih zcap cardZ
    let h (t : α) := if t∈B then 0 else f t+1
    have side {t : α} (ht : t∈B) {u : α} (hu : u∈Z) : g u≠g t := by
      obtain ⟨hu,nu⟩ := mem_sdiff.mp hu
      have nx : u≠x := fun e => nu (e ▸ mem_insert_self ..)
      have ny : u≠y := fun e => nu (e ▸ Finset.mem_insert_of_mem (mem_singleton_self y))
      obtain ⟨h₁,h₂⟩ := apart u hu nx ny
      rcases (show t=x ∨ t=y by simpa [B] using ht) with rfl|rfl <;> assumption
    refine ⟨h,?_,?_,?_⟩
    · intro r
      cases r with
      | zero =>
        have eq : X.filter (fun t => h t=0)=B := by
          ext t
          by_cases ht : t∈B
          · simp [ht,h,hsub ht]
          · simp [ht,h]
        rw [eq,cardB]
      | succ r =>
        have eq : X.filter (fun t => h t=r+1)=Z.filter (fun t => f t=r) := by
          ext t
          by_cases ht : t∈B <;> simp [h,Z,ht]
        rw [eq]
        exact hf r
    · have eq : X.image h=insert 0 ((Z.image f).image Nat.succ) := by
        ext r
        rcases r with _|r
        · obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<B.card)
          have zero : 0∈X.image h := mem_image.mpr ⟨t,hsub ht,by simp [h,ht]⟩
          simp [zero]
        · simp only [mem_insert,Nat.succ_ne_zero,false_or,mem_image]
          constructor
          · rintro ⟨t,tx,et⟩
            have b : t∉B := fun ht => by simp [h,ht] at et
            exact ⟨f t,⟨t,mem_sdiff.mpr ⟨tx,b⟩,rfl⟩,by simpa [h,b] using et⟩
          · rintro ⟨j,⟨t,tz,rfl⟩,ej⟩
            obtain ⟨tx,b⟩ := mem_sdiff.mp tz
            exact ⟨t,tx,by simpa [h,b] using ej⟩
      rw [eq,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective,labels]
    · intro t tx u ux equal
      by_cases tb : t∈B
      · by_cases ub : u∈B
        · simp [h,tb,ub]
        · exact (side tb (mem_sdiff.mpr ⟨ux,ub⟩) equal.symm).elim
      · by_cases ub : u∈B
        · exact (side ub (mem_sdiff.mpr ⟨tx,tb⟩) equal).elim
        · simp [h,tb,ub,coarse _ (mem_sdiff.mpr ⟨tx,tb⟩) _ (mem_sdiff.mpr ⟨ux,ub⟩) equal]

end MagnitudeCounting
