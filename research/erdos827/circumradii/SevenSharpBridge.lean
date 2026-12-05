import TwelveObstruction
import ThresholdConicGP
import SignedTransfer

/-! Sharp thresholds for general-position hyperbola points and for positive nonunit magnitudes. -/
open Finset EuclideanGeometry Erdos827 RectangularCircumradii
namespace SharpHyperbola

theorem curve_least (upper : Signed.MagnitudeBound 7) :
    IsLeast {n | ThresholdConicGP.Bound n} 13 := by
  classical
  constructor
  · intro T nz sz gp
    exact Signed.hyperbola_of_magnitudes upper T nz gp sz
  · intro n hn
    by_contra! small
    obtain ⟨x,hp,inj,no,e1,e2,e3⟩ := HyperbolaPasch.six_parameters
    let T := univ.image (Pasch12.parameter x)
    have sz : T.card=12 := by
      change (univ.image (Pasch12.parameter x)).card=12
      rw [card_image_of_injective _ (Pasch12.parameter_injective x hp inj)]
      simp
    have nz (t) (ht : t∈T) : t≠0 := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact Pasch12.parameter_ne x hp i
    have image : T.image point=Pasch12.points x := by simp only [T,Pasch12.points,image_image,Function.comp_def]
    have gp := Pasch12.general x hp (fun a b c d _ _ _ _ _ => no a b c d)
    obtain ⟨Y,hy,card,good⟩ := hn T nz (by omega) (image.symm ▸ gp.2)
    exact Pasch12.bad x hp e1 e2 e3 Y (image ▸ hy) card good

theorem magnitude_least (upper : Signed.MagnitudeBound 7) :
    IsLeast {n | Signed.MagnitudeBound n} 7 := by
  classical
  refine ⟨upper,?_⟩
  intro n hn
  by_contra! small
  obtain ⟨x,hp,inj,no,e1,e2,e3⟩ := HyperbolaPasch.six_parameters
  let S : Finset ℝ := univ.image x
  have sc : S.card=6 := by change (univ.image x).card=6; rw [card_image_of_injective _ inj]; simp
  obtain ⟨A,sa,ac⟩ := exists_subset_card_eq (show n≤S.card by omega)
  let y := A.orderEmbOfFin ac
  have pre (i : Fin n) : ∃ j : Fin 6,x j=y i := by
    obtain ⟨j,_,e⟩ := mem_image.mp (sa (A.orderEmbOfFin_mem ac i))
    exact ⟨j,e⟩
  choose g he using pre
  have pos (i : Fin n) : 0<y i := he i ▸ hp _
  have nu : Signed.Nonunit y := by
    intro a b c d _ _ _ _ _ _
    rw [← he a,← he b,← he c,← he d]
    exact no _ _ _ _
  obtain ⟨f,_,good⟩ := hn y pos y.strictMono nu
  obtain ⟨i,j,ne,eq⟩ := Pasch12.repeat_triple x e1 e2 e3 (g ∘ f)
  have repr : y ∘ f=x ∘ (g ∘ f) := funext fun k => (he (f k)).symm
  rw [← repr] at eq
  exact ne (injective_tripleValue _ good eq)

end SharpHyperbola
