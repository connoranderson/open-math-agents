import Erdos827Bound.ShadowStats

/-! Extensions of a face by one vertex and their weighted incidence counts. -/

open Finset
namespace Erdos827Bound
namespace NineCut
variable {α : Type*} [DecidableEq α] {X T Q : Finset α} {F : Finset (Finset α)}

/-- The triple itself and the vertices completing it to a poor quartet. -/
def block (X : Finset α) (F : Finset (Finset α)) (T : Finset α) : Finset α :=
  T ∪ ((X \ T).filter (fun x => insert x T ∈ F))

theorem block_subset (ht : T ⊆ X) : block X F T ⊆ X :=
  union_subset ht ((filter_subset _ _).trans sdiff_subset)

theorem self_subset_block : T ⊆ block X F T := subset_union_left

theorem mem_block_of_notMem {x : α} (hx : x ∉ T) :
    x ∈ block X F T ↔ x ∈ X ∧ insert x T ∈ F := by simp [block,hx]

theorem single_extension {u v : Finset α} (hs : u ⊆ v) (hc : v.card=u.card+1) :
    ∃ x ∈ v \ u, insert x u=v := by
  obtain ⟨x,e⟩ := card_eq_one.mp (show (v\u).card=1 by rw [card_sdiff_of_subset hs,hc];omega)
  exact ⟨x,e ▸ mem_singleton_self _,by rw [insert_eq,←e,sdiff_union_of_subset hs]⟩

theorem insert_inj_absent {u : Finset α} {x y : α} (hx : x ∉ u) (e : insert x u=insert y u) :
    x=y := (mem_insert.mp (e ▸ mem_insert_self x u)).resolve_right hx

theorem completions_image (hf : F ⊆ X.powersetCard 4) (ht : T.card=3) :
    (F.filter (T⊆·)) = ((X\T).filter (fun x => insert x T ∈ F)).image (fun x => insert x T) := by
  ext Q
  constructor
  · intro hm
    obtain ⟨hp,hs⟩ := mem_filter.mp hm
    obtain ⟨hQ,h4⟩ := mem_powersetCard.mp (hf hp)
    obtain ⟨x,hx,e⟩ := single_extension hs (by omega)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hQ (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,e ▸ hp⟩,e⟩
  · intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,subset_insert ..⟩

theorem block_card (hf : F ⊆ X.powersetCard 4) (ht : T.card=3) :
    (block X F T).card = 3+shadowUp F T := by
  rw [block,card_union_of_disjoint,ht,shadowUp,completions_image hf ht,card_image_of_injOn]
  · intro x hx y _ e
    exact insert_inj_absent (mem_sdiff.mp (mem_filter.mp hx).1).2 e
  · apply disjoint_left.mpr
    intro x hx h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 hx

theorem face_in_block (hf : F ⊆ X.powersetCard 4) (hQ : Q ∈ F)
    (hT : T ∈ Q.powersetCard 3) : Q ⊆ block X F T := by
  obtain ⟨ht,ht3⟩ := mem_powersetCard.mp hT
  obtain ⟨hx,h4⟩ := mem_powersetCard.mp (hf hQ)
  obtain ⟨y,hy,e⟩ := single_extension ht (by omega)
  rw [←e,insert_subset_iff]
  exact ⟨(mem_block_of_notMem (mem_sdiff.mp hy).2).mpr ⟨hx (mem_sdiff.mp hy).1,e ▸ hQ⟩,
    self_subset_block⟩

/-- A sum over one-point extensions of poor quartets, regrouped by the quintet. -/
theorem sum_extensions (hf : F ⊆ X.powersetCard 4) (g : Finset α → ℕ) :
    (∑ Q∈F, ∑ x∈X\Q,g (insert x Q)) =
      ∑ Y∈X.powersetCard 5, shadowDown F Y*g Y := by
  have eq (Q) (hQ : Q ∈ F) :
      ((X\Q).image (fun x => insert x Q)) = (X.powersetCard 5).filter (Q⊆·) := by
    obtain ⟨hq,h4⟩ := mem_powersetCard.mp (hf hQ)
    ext Y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨xx,xq⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset xx hq,by rw [card_insert_of_notMem xq,h4]⟩,subset_insert ..⟩
    · intro h
      obtain ⟨hy,hs⟩ := mem_filter.mp h
      obtain ⟨yx,y5⟩ := mem_powersetCard.mp hy
      obtain ⟨x,hx,e⟩ := single_extension hs (by omega)
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨yx (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,e⟩
  calc
    _ = ∑ Q∈F, ∑ Y∈(X.powersetCard 5).filter (Q⊆·),g Y := by
      refine sum_congr rfl fun Q hQ => ?_
      rw [←eq Q hQ,sum_image]
      intro x hx y _ e
      exact insert_inj_absent (mem_sdiff.mp hx).2 e
    _ = ∑ Y∈X.powersetCard 5, ∑ Q∈F.filter (·⊆Y),g Y := by
      simp_rw [sum_filter]
      exact sum_comm
    _ = _ := by simp [shadowDown]

end NineCut
end Erdos827Bound
