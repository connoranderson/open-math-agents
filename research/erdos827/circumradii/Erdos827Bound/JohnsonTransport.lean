import JohnsonDefs
import WedgeTransport

open Finset
namespace JohnsonNine
variable {α : Type*} [DecidableEq α]

/-- Apply the extremal shifted-family calculation to the result of compression. -/
theorem finite_cut_of {F : Finset (Finset (Fin 9))} (hF : F⊆(univ : Finset (Fin 9)).powersetCard 3)
    (hq : 18≤tetrahedra F)
    (compress : ∀ G ⊆ (univ : Finset (Fin 9)).powersetCard 3,
      ∃ G'⊆(univ : Finset (Fin 9)).powersetCard 3, downward G' ∧ G'.card=G.card ∧
        internal G ≤ internal G' ∧ tetrahedra G≤tetrahedra G')
    (shifted : ∀ G ⊆ (univ : Finset (Fin 9)).powersetCard 3, downward G → 18≤tetrahedra G →
      108*(84-G.card)+29*internal G ≤ 522*G.card) :
    108*(84-F.card)+29*internal F ≤ 522*F.card := by
  obtain ⟨G,hG,hd,hc,hi,hg⟩ := compress F hF
  have h := shifted G hG hd (hq.trans hg)
  omega

private theorem deg9 {B T : Finset α} (hB : B.card=9) (hT : T∈B.powersetCard 3) :
    ((B.powersetCard 3).filter (fun U => (T∩U).card=2)).card = 18 := by
  classical
  obtain ⟨ht,ht3⟩ := mem_powersetCard.mp hT
  let S := (T.powersetCard 2) ×ˢ (B \ T)
  let f (p : Finset α × α) := insert p.2 p.1
  have shape {p : Finset α × α} (hp : p∈S) : T∩f p=p.1 ∧ f p\T={p.2} := by
    obtain ⟨hh,hz⟩ := mem_product.mp hp
    obtain ⟨hpT,_⟩ := mem_powersetCard.mp hh
    have hn := (mem_sdiff.mp hz).2
    constructor
    · ext x
      simp only [mem_inter,f,mem_insert]
      grind
    · ext x
      simp only [mem_sdiff,f,mem_insert,mem_singleton]
      grind
  have eq : (B.powersetCard 3).filter (fun U => (T∩U).card=2) = S.image f := by
    ext U
    constructor
    · intro hu
      obtain ⟨hu,hi⟩ := mem_filter.mp hu
      obtain ⟨hux,hu3⟩ := mem_powersetCard.mp hu
      have hm := card_sdiff_add_card_inter U T
      rw [inter_comm] at hm
      obtain ⟨z,hz⟩ := card_eq_one.mp (by omega : (U\T).card=1)
      have hzm : z∈U\T := hz ▸ mem_singleton_self z
      refine mem_image.mpr ⟨(T∩U,z),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hi⟩,
        mem_sdiff.mpr ⟨hux (mem_sdiff.mp hzm).1,(mem_sdiff.mp hzm).2⟩⟩,?_⟩
      change insert z (T∩U)=U
      rw [insert_eq,← hz,inter_comm,sdiff_union_inter]
    · intro hu
      obtain ⟨⟨P,z⟩,hp,rfl⟩ := mem_image.mp hu
      obtain ⟨hh,hz⟩ := mem_product.mp hp
      obtain ⟨hpt,hp2⟩ := mem_powersetCard.mp hh
      obtain ⟨hzB,hzT⟩ := mem_sdiff.mp hz
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hzB (hpt.trans ht),
        by simp [f,card_insert_of_notMem (fun hz => hzT (hpt hz)),hp2]⟩,?_⟩
      rw [(shape hp).1];exact hp2
  rw [eq,card_image_of_injOn,card_product,card_powersetCard,ht3,card_sdiff_of_subset ht,hB,ht3]
  · decide
  · intro p hp q hq h
    exact Prod.ext ((shape hp).1.symm.trans (h ▸ (shape hq).1))
      (Finset.singleton_inj.mp ((shape hp).2.symm.trans (h ▸ (shape hq).2)))

private theorem expansion_fin {A : Finset (Finset (Fin 9))} (hA : A ⊆ (univ : Finset (Fin 9)).powersetCard 3)
    (hgood : 18 ≤ (((univ : Finset (Fin 9)).powersetCard 4).filter
      (fun Q => ∀ T∈Q.powersetCard 3,T∉A)).card)
    (finite_cut : ∀ F⊆(univ : Finset (Fin 9)).powersetCard 3, 18≤tetrahedra F →
      108*(84-F.card)+29*internal F ≤ 522*F.card) :
    108*A.card ≤ 29*(∑ T∈A,((((univ : Finset (Fin 9)).powersetCard 3)\A).filter
      (fun U => (T∩U).card=2)).card) := by
  classical
  let V := (univ : Finset (Fin 9)).powersetCard 3
  let F := V\A
  have hF : F⊆V := sdiff_subset
  have hgood' : 18 ≤ tetrahedra F := by
    apply hgood.trans (card_le_card ?_)
    intro Q hQ
    obtain ⟨hQ,hn⟩ := mem_filter.mp hQ
    exact mem_filter.mpr ⟨hQ,fun T ht => mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩,hn T ht⟩⟩
  have hbound := finite_cut F hF hgood'
  have cardV : V.card=84 := by dsimp [V];rw [card_powersetCard];rfl
  have hf : F.card+A.card=84 := (card_sdiff_add_card_eq_card hA).trans cardV
  have symm : (∑ T∈A,(F.filter (fun U => (T∩U).card=2)).card) =
      ∑ U∈F,(A.filter (fun T => (U∩T).card=2)).card := by
    simp_rw [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simp only [inter_comm]
  have hs : (∑ U∈F,(A.filter (fun T => (U∩T).card=2)).card)+internal F = F.card*18 := by
    unfold internal
    rw [← sum_add_distrib]
    refine sum_const_nat fun U hu => ?_
    have den := deg9 (by simp : (univ : Finset (Fin 9)).card=9) (hF hu)
    calc _ = ((A∪F).filter (fun T => (U∩T).card=2)).card := by
              rw [filter_union,card_union_of_disjoint]
              exact disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_filter.mp hx).1)
         _ = 18 := by rwa [union_sdiff_of_subset hA]
  change 108*A.card ≤ 29*(∑ T∈A,(F.filter (fun U => (T∩U).card=2)).card)
  rw [symm]
  omega

set_option maxRecDepth 10000 in
/-- Relabel any nine vertices by Fin 9 and transfer the directed Johnson cut and
the count of four-sets avoiding all forbidden triples. -/
theorem expansion_of_finite {B : Finset α} (hB : B.card=9) {A : Finset (Finset α)}
    (hA : A⊆B.powersetCard 3) (hgood :18≤((B.powersetCard 4).filter
      (fun Q => ∀ T∈Q.powersetCard 3,T∉A)).card)
    (finite_cut : ∀ F⊆(univ : Finset (Fin 9)).powersetCard 3, 18≤tetrahedra F →
      108*(84-F.card)+29*internal F ≤ 522*F.card) :
    108*A.card ≤ 29*(∑ T∈A,((B.powersetCard 3 \ A).filter (fun U => (T∩U).card=2)).card) := by
  classical
  let e := LinkWedges.enum hB
  let emb := LinkWedges.liftEmb e
  let V := (univ : Finset (Fin 9)).powersetCard 3
  let A' := V.filter (fun T => T.map e ∈ A)
  have all3 : V.map emb = B.powersetCard 3 := by
    rw [← LinkWedges.map_enum hB,powersetCard_map]
  have eqA : A'.map emb=A := by
    ext T
    constructor
    · intro h
      obtain ⟨S,hs,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hs).2
    · intro h
      have hh := hA h
      rw [← all3] at hh
      obtain ⟨S,hs,rfl⟩ := mem_map.mp hh
      exact mem_map.mpr ⟨S,mem_filter.mpr ⟨hs,h⟩,rfl⟩
  have all4 : (((univ : Finset (Fin 9)).powersetCard 4).map emb) = B.powersetCard 4 := by
    rw [← LinkWedges.map_enum hB,powersetCard_map]
  have transfer : (((B.powersetCard 4).filter (fun Q => ∀ T∈Q.powersetCard 3,T∉A)).card) =
      ((((univ : Finset (Fin 9)).powersetCard 4).filter (fun Q => ∀ T∈Q.powersetCard 3,T∉A')).card) := by
    rw [← all4,← eqA,filter_map,card_map]
    congr 1
    apply filter_congr
    intro Q hQ
    change (∀ T∈(Q.map e).powersetCard 3, T∉A'.map emb) ↔ _
    rw [powersetCard_map]
    constructor
    · intro h t ht htA
      exact h (emb t) (mem_map.mpr ⟨t,ht,rfl⟩) (mem_map.mpr ⟨t,htA,rfl⟩)
    · intro h t ht htA
      obtain ⟨s,hs,rfl⟩ := mem_map.mp ht
      change emb s ∈ A'.map emb at htA
      rw [Finset.mem_map'] at htA
      exact h s hs htA
  rw [transfer] at hgood
  have H := expansion_fin (A:=A') (filter_subset ..) hgood finite_cut
  rw [← eqA,card_map,sum_map,← all3,← Finset.map_sdiff]
  convert H using 1
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [filter_map,card_map]
  congr 1
  apply filter_congr
  intro u hu
  change ((t.map e ∩ u.map e).card=2) ↔ _
  rw [← map_inter,card_map]

end JohnsonNine
