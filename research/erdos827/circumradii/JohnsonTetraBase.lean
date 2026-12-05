import Erdos827Bound.JohnsonLower
import NineCutBase
open Finset
namespace JohnsonNine

/-- A quadruple in a shifted triple family is counted once by its largest triple
and the strictly smaller point that completes this triple. -/
theorem tetrahedra_as_minimum {F : Finset (Finset (Fin 9))}
    (hF : F ⊆ (univ : Finset (Fin 9)).powersetCard 3) (hd : downward F) :
    tetrahedra F = ∑ T∈F, ((univ : Finset (Fin 9)).filter (fun z => ∀x∈T,z<x)).card := by
  classical
  let B (T : Finset (Fin 9)) := (univ : Finset (Fin 9)).filter (fun z => ∀x∈T,z<x)
  let G := ((univ : Finset (Fin 9)).powersetCard 4).filter (fun Q => Q.powersetCard 3 ⊆ F)
  let push (p : (T : Finset (Fin 9)) × Fin 9) := insert p.2 p.1
  have image_eq : (F.sigma B).image push = G := by
    ext Q
    constructor
    · intro h
      obtain ⟨⟨T,z⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hT,hz⟩ := mem_sigma.mp hp
      have hzlt := (mem_filter.mp hz).2
      have hzt : z∉T := fun h => (lt_irrefl z) (hzlt z h)
      have h3 := (mem_powersetCard.mp (hF hT)).2
      have h4 : (insert z T).card=4 := by rw [card_insert_of_notMem hzt,h3]
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,h4⟩,?_⟩
      intro U hU
      obtain ⟨hsub,hu⟩ := mem_powersetCard.mp hU
      change U ⊆ insert z T at hsub
      obtain ⟨y,hy,he⟩ := Erdos827Bound.NineCut.single_extension hsub (by omega : (insert z T).card=U.card+1)
      obtain ⟨hyins,hyu⟩ := mem_sdiff.mp hy
      have er : (insert z T).erase y=U := by rw [←he,erase_insert hyu]
      rw [← er]
      rcases mem_insert.mp hyins with rfl|hyt
      · simpa [hzt] using hT
      · have hzy := hzlt y hyt
        rw [erase_insert_of_ne hzy.ne]
        exact lower_any hd hT hzy hyt hzt
    · intro h
      obtain ⟨hq,hin⟩ := mem_filter.mp h
      obtain ⟨_,h4⟩ := mem_powersetCard.mp hq
      have hne : Q.Nonempty := card_pos.mp (by omega)
      let z := Q.min' hne
      have hz : z∈Q := min'_mem Q hne
      have hT : Q.erase z ∈ F := hin (mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hz,h4]⟩)
      have hbefore : z ∈ B (Q.erase z) := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,fun y hy => ?_⟩
        exact lt_of_le_of_ne (min'_le Q _ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
      exact mem_image.mpr ⟨⟨Q.erase z,z⟩,mem_sigma.mpr ⟨hT,hbefore⟩,insert_erase hz⟩
  have inj : Set.InjOn push ↑(F.sigma B) := by
    rintro ⟨T,z⟩ hp ⟨U,w⟩ hu he
    have hz := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hw := (mem_filter.mp (mem_sigma.mp hu).2).2
    change insert z T = insert w U at he
    have hwI : w∈insert z T := he ▸ mem_insert_self w U
    have hzI : z∈insert w U := he ▸ mem_insert_self z T
    have eq : z=w := by
      by_contra h
      have u := (mem_insert.mp hwI).resolve_left (Ne.symm h)
      have v := (mem_insert.mp hzI).resolve_left h
      exact (lt_asymm (hz w u)) (hw z v)
    subst w
    have hzt : z∉T := fun v => (lt_irrefl z) (hz z v)
    have hzu : z∉U := fun v => (lt_irrefl z) (hw z v)
    have e := congrArg (fun Q => Q.erase z) he
    simp only [erase_insert hzt,erase_insert hzu] at e
    cases e
    rfl
  change G.card = ∑ T∈F, (B T).card
  rw [←image_eq,card_image_of_injOn inj,card_sigma]

end JohnsonNine
