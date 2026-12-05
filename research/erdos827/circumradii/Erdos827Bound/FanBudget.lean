import WedgeDefs

open Finset LinkWedges
namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

abbrev PairCap (c : Finset α → κ) (X : Finset α) : Prop :=
  ∀ P ⊆ X, #P = 2 → ∀ k, #{z ∈ X \ P | c (insert z P) = k} ≤ 2

/-- Monochromatic triangles through one point are edges of a link graph of maximum degree two. -/
theorem fan_count_le {c : Finset α → κ} {X : Finset α} (cap : PairCap c X)
    {a : α} (ha : a ∈ X) (k : κ) :
    #((X.powersetCard 3).filter (fun T => a ∈ T ∧ c T = k)) ≤ #X-1 := by
  classical
  let G := (X.powersetCard 3).filter (fun T => a ∈ T ∧ c T = k)
  let V := X.erase a
  have h : #G*2 ≤ #V*2 := by
    refine card_mul_le_card_mul (fun (T : Finset α) (b : α) => b ∈ T) ?_ ?_
    · intro T ht
      obtain ⟨ht,hat,_⟩ := mem_filter.mp ht
      obtain ⟨ht,ht3⟩ := mem_powersetCard.mp ht
      have e : V.bipartiteAbove (fun T b => b ∈ T) T = T.erase a := by
        ext b
        simp only [V,bipartiteAbove,mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ht h.2⟩,h.2⟩⟩
      rw [e,card_erase_of_mem hat,ht3]
    · intro b hb
      obtain ⟨hne,hbx⟩ := mem_erase.mp hb
      let P : Finset α := {a,b}
      have hp : P ⊆ X := by simpa [P,insert_subset_iff] using And.intro ha hbx
      have hp2 : #P = 2 := card_pair hne.symm
      have H := cap P hp hp2 k
      let C := (X \ P).filter fun z => c (insert z P) = k
      refine (card_le_card (t := C.image (fun z => insert z P)) ?_).trans (card_image_le.trans H)
      intro T ht
      obtain ⟨ht,hbt⟩ := mem_filter.mp ht
      obtain ⟨ht,hat,hk⟩ := mem_filter.mp ht
      obtain ⟨htx,ht3⟩ := mem_powersetCard.mp ht
      have hpt : P ⊆ T := by simpa [P,insert_subset_iff] using And.intro hat hbt
      have hl : #(T \ P) = 1 := by rw [card_sdiff_of_subset hpt,ht3,hp2]
      obtain ⟨z,hz⟩ := card_eq_one.mp hl
      have hzm : z ∈ T \ P := hz ▸ mem_singleton_self z
      have he : insert z P = T := by rw [insert_eq, ← hz,sdiff_union_of_subset hpt]
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨htx (mem_sdiff.mp hzm).1,(mem_sdiff.mp hzm).2⟩,he ▸ hk⟩,he⟩
  have hV : #V = #X-1 := card_erase_of_mem ha
  change #G ≤ #X-1
  omega

private theorem two_faces {c : Finset α → κ} {X : Finset α} {k : ℕ}
    {p : Finset (Finset α)} (hp : p ∈ samePairs c X k) {T : Finset α} (ht : T ∈ p) :
    ∃ U, U ∈ X.powersetCard 3 ∧ U ≠ T ∧ c U = c T ∧ p = {T,U} ∧ #(T ∪ U) = k := by
  obtain ⟨htri,hp2,hm,hs⟩ := mem_samePairs.mp hp
  have h1 : #(p.erase T) = 1 := by rw [card_erase_of_mem ht,hp2]
  obtain ⟨U,he⟩ := card_eq_one.mp h1
  have hu : U ∈ p.erase T := he ▸ mem_singleton_self U
  have eq : p = {T,U} := by rw [← he,insert_erase ht]
  exact ⟨U,mem_powersetCard.mpr (htri U (mem_erase.mp hu).2),(mem_erase.mp hu).1,
    hm U (mem_erase.mp hu).2 T ht,eq,by simpa [eq,support] using hs⟩

theorem edge_pairs60 {c : Finset α → κ} {X : Finset α} (cap : PairCap c X) (hX : #X = 60) :
    #(samePairs c X 4) ≤ 51330 := by
  classical
  let Tr := X.powersetCard 3
  let P := samePairs c X 4
  have h : #P*2 ≤ #Tr*3 := by
    refine card_mul_le_card_mul (fun (p : Finset (Finset α)) (T : Finset α) => T ∈ p) ?_ ?_
    · intro p hp
      obtain ⟨htri, hcard,_,_⟩ := mem_samePairs.mp hp
      have e : Tr.bipartiteAbove (fun p T => T ∈ p) p = p := by
        ext T
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powersetCard.mpr (htri T h),h⟩⟩
      rw [e,hcard]
    · intro T ht
      obtain ⟨htx,ht3⟩ := mem_powersetCard.mp ht
      let cand := Tr.filter (fun U => #(T ∩ U) = 2 ∧ c U = c T)
      refine (card_le_card (t := cand.image (fun U => ({T,U} : Finset (Finset α)))) ?_).trans
        (card_image_le.trans (card_edge_sharing_le cap htx ht3))
      intro p hp
      obtain ⟨hpp,htp⟩ := mem_filter.mp hp
      obtain ⟨U,hu,_,hc,he,hs⟩ := two_faces hpp htp
      have hU := (mem_powersetCard.mp hu).2
      have H := card_union_add_card_inter T U
      exact mem_image.mpr ⟨U,mem_filter.mpr ⟨hu,by omega,hc⟩,he.symm⟩
  have ht : #Tr = 34220 := by dsimp [Tr]; rw [card_powersetCard,hX]; rfl
  change #P ≤ 51330
  omega

private abbrev Flag (α : Type*) := Sigma (fun _ : Finset α => α)

private def flags (X : Finset α) : Finset (Flag α) := (X.powersetCard 3).sigma id

private abbrev relates (f : Flag α) (p : Finset (Finset α)) : Prop :=
  f.1 ∈ p ∧ ∀ U ∈ p, f.2 ∈ U

private theorem pair_flags {c : Finset α → κ} {X : Finset α} {k : ℕ}
    {p : Finset (Finset α)} (hp : p ∈ samePairs c X k) :
    #((flags X).filter (fun f => relates f p)) = 2*(6-k) := by
  classical
  obtain ⟨ht,hp2,hm,hs⟩ := mem_samePairs.mp hp
  obtain ⟨T,U,ne,e⟩ := card_eq_two.mp hp2
  subst p
  have htT := ht T (by simp)
  have htU := ht U (by simp)
  have deg : (flags X).filter (fun f => relates f {T,U}) =
      ({T,U} : Finset (Finset α)).sigma (fun _ => T ∩ U) := by
    ext f
    simp only [flags, relates,mem_filter,mem_sigma,mem_insert,mem_singleton,mem_inter]
    constructor
    · rintro ⟨_,hf,hall⟩
      exact ⟨hf,hall T (Or.inl rfl), hall U (Or.inr rfl)⟩
    · rintro ⟨hf,haT,haU⟩
      have htri : f.1 ∈ X.powersetCard 3 :=
        mem_powersetCard.mpr (ht f.1 (by simpa using hf))
      refine ⟨⟨htri,?_⟩,hf,?_⟩
      · rcases hf with h|h
        · exact h ▸ haT
        · exact h ▸ haU
      · intro A hA
        rcases hA with rfl|rfl
        · exact haT
        · exact haU
  have huh : #(T ∪ U) = k := by simpa [support] using hs
  have h := card_union_add_card_inter T U
  rw [deg,card_sigma,sum_const_nat (f := fun _ => #(T ∩ U)) (m := #(T ∩ U)) (by simp),card_pair ne]
  omega

private theorem flag_count {c : Finset α → κ} {X : Finset α}
    (cap : PairCap c X) (hX : #X = 60) {f : Flag α} (hf : f ∈ flags X) :
    #((samePairs c X 4 ∪ samePairs c X 5).filter (relates f)) ≤ 58 := by
  classical
  obtain ⟨hT, haT⟩ := mem_sigma.mp hf
  obtain ⟨hTX,hT3⟩ := mem_powersetCard.mp hT
  let G := (X.powersetCard 3).filter (fun U => f.2 ∈ U ∧ c U = c f.1)
  have hg : f.1 ∈ G := mem_filter.mpr ⟨hT,haT,rfl⟩
  have H := fan_count_le cap (hTX haT) (c f.1)
  change #G ≤ #X-1 at H
  have hG := card_erase_of_mem hg
  refine (card_le_card (t := (G.erase f.1).image (fun U => ({f.1,U} : Finset (Finset α)))) ?_).trans
    (card_image_le.trans (by omega))
  intro p hp
  obtain ⟨hu,htp,hap⟩ := mem_filter.mp hp
  obtain ⟨k,hk⟩ : ∃ k : ℕ, p ∈ samePairs c X k := by
    rcases mem_union.mp hu with h|h
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  obtain ⟨U,hU,ne,hc,eq,_⟩ := two_faces hk htp
  have hu : U ∈ p := by simp [eq]
  exact mem_image.mpr ⟨U, mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hU,hap U hu,hc⟩⟩,eq.symm⟩

/-- Count a collision once for each common point and each choice of a marked triangle. -/
theorem common_vertex_budget60 {c : Finset α → κ} {X : Finset α}
    (cap : PairCap c X) (hX : #X = 60) :
    2*#(samePairs c X 4) + #(samePairs c X 5) ≤ 2977140 := by
  classical
  let P := samePairs c X 4 ∪ samePairs c X 5
  have hd : Disjoint (samePairs c X 4) (samePairs c X 5) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h4 := (mem_samePairs.mp hp).2.2.2
    have h5 := (mem_samePairs.mp hq).2.2.2
    omega
  have hflags : #(flags X) = 102660 := by
    rw [flags,card_sigma,sum_const_nat (m := 3) (by
      intro t ht; exact (mem_powersetCard.mp ht).2),card_powersetCard,hX]
    rfl
  have htotal : (∑ p ∈ P, #((flags X).filter (fun f => relates f p))) ≤ #(flags X)*58 := by
    calc _ = ∑ f ∈ flags X, #(P.filter (relates f)) :=
               sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := flags X)
                 (fun p f => relates f p)
         _ ≤ ∑ _f ∈ flags X, 58 := sum_le_sum fun f hf => flag_count cap hX hf
         _ = _ := by simp
  dsimp [P] at htotal
  rw [sum_union hd,sum_const_nat (m := 4) (fun p hp => by
    simpa using pair_flags (k := 4) hp),sum_const_nat (m := 2) (fun p hp => by
    simpa using pair_flags (k := 5) hp),hflags] at htotal
  omega


end Erdos827Bound
