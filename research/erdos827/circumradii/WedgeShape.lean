import WedgeFlags
open Finset
namespace LinkWedges
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

@[simp] theorem support_pair (T U : Finset α) : support {T,U}=T∪U := by
  simp [support]

theorem neighbor_data {c : Finset α → κ} {X T U : Finset α} (h : U ∈ neighbors c X T) :
    T ⊆ X ∧ U ⊆ X ∧ T.card=3 ∧ U.card=3 ∧ (T∩U).card=2 ∧ c U = c T := by
  have hn := mem_neighbors.mp h
  have hp := mem_samePairs.mp hn.2.2
  have ht := hp.1 T (by simp)
  have hu := hp.1 U (by simp)
  have h4 := hp.2.2.2
  simp only [support_pair] at h4
  have hi := card_union_add_card_inter T U
  exact ⟨ht.1,hu.1,ht.2,hu.2,by omega,hp.2.2.1 U (by simp) T (by simp)⟩

theorem chord_triangle_cap {c : Finset α → κ} {X : Finset α}
    (cap : ∀ P ⊆ X, P.card=2 → ∀ r, ((X \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    {P : Finset α} (hP : P ⊆ X) (h2 : P.card=2) (r : κ) :
    ((X.powersetCard 3).filter (fun T => P ⊆ T ∧ c T=r)).card ≤ 2 := by
  classical
  refine (card_le_card (t := ((X \ P).filter (fun z => c (insert z P)=r)).image (fun z => insert z P)) ?_).trans
    (card_image_le.trans (cap P hP h2 r))
  intro T hT
  obtain ⟨ht,hpt,hc⟩ := mem_filter.mp hT
  obtain ⟨htx,ht3⟩ := mem_powersetCard.mp ht
  have hs : (T \ P).card=1 := by rw [card_sdiff_of_subset hpt,ht3,h2]
  obtain ⟨z,hz⟩ := card_eq_one.mp hs
  have hzm : z ∈ T \ P := hz ▸ mem_singleton_self z
  have he : insert z P=T := by rw [insert_eq,← hz,sdiff_union_of_subset hpt]
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨htx (mem_sdiff.mp hzm).1,(mem_sdiff.mp hzm).2⟩,he ▸ hc⟩,he⟩

/-- The two shared chords at a wedge center are necessarily different. Their union
is the whole central triangle. Their single common vertex lies in both ends. -/
theorem wedge_shape {c : Finset α → κ} {X T U V : Finset α}
    (cap : ∀ P ⊆ X, P.card=2 → ∀ r, ((X \ P).filter (fun z => c (insert z P)=r)).card ≤ 2)
    (hu : U ∈ neighbors c X T) (hv : V ∈ neighbors c X T) (hn : U ≠ V) :
    T ⊆ U∪V ∧ ((T∩U)∩(T∩V)).card=1 ∧ ((U∪V).card=4 ∨ (U∪V).card=5) := by
  classical
  obtain ⟨htx,hux,ht,hu3,htu,huc⟩ := neighbor_data hu
  obtain ⟨_,hvx,_,hv3,htv,hvc⟩ := neighbor_data hv
  have hut := (mem_neighbors.mp hu).2.1
  have hvt := (mem_neighbors.mp hv).2.1
  have hdiff : T∩U ≠ T∩V := by
    intro he
    let F := (X.powersetCard 3).filter (fun S => T∩U ⊆ S ∧ c S=c T)
    have hf := chord_triangle_cap cap (inter_subset_left.trans htx) htu (c T)
    have hsub : ({T,U,V} : Finset (Finset α)) ⊆ F := by
      intro S h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨htx,ht⟩,inter_subset_left,rfl⟩
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hux,hu3⟩,inter_subset_right,huc⟩
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hvx,hv3⟩,he ▸ inter_subset_right,hvc⟩
    have hl := card_le_card hsub
    have hthree : ({T,U,V} : Finset (Finset α)).card=3 := by
      simp [hut.symm,hvt.symm,hn]
    change F.card ≤ 2 at hf
    omega
  have hsmall : T∩U ∪ (T∩V) ⊆ T := union_subset inter_subset_left inter_subset_left
  have hge : 3≤(T∩U ∪ (T∩V)).card := by
    by_contra! h
    have h1 := eq_of_subset_of_card_le (subset_union_left (s₁:=T∩U) (s₂:=T∩V)) (by omega)
    have h2 := eq_of_subset_of_card_le (subset_union_right (s₁:=T∩U) (s₂:=T∩V)) (by omega)
    exact hdiff (h1.trans h2.symm)
  have heq := eq_of_subset_of_card_le hsmall (by omega)
  have hcore := card_union_add_card_inter (T∩U) (T∩V)
  rw [heq,ht,htu,htv] at hcore
  have hcover : T⊆U∪V := by
    rw [← heq]
    exact union_subset_union inter_subset_right inter_subset_right
  have hinside : T∩U ∩ (T∩V) ⊆ U∩V := inter_subset_inter inter_subset_right inter_subset_right
  have hgeuv := card_le_card hinside
  have huvc := card_union_add_card_inter U V
  have hleuv : (U∩V).card < 3 := by
    by_contra! hh
    have h1 := eq_of_subset_of_card_le (inter_subset_left (s₁:=U) (s₂:=V)) (by omega)
    have h2 := eq_of_subset_of_card_le (inter_subset_right (s₁:=U) (s₂:=V)) (by omega)
    exact hn (h1.symm.trans h2)
  exact ⟨hcover,by omega,by omega⟩

end LinkWedges
