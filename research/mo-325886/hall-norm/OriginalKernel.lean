import KernelPowerSeries

open PowerSeries
namespace HuchtKernel

private noncomputable def dbl {R : Type*} [CommRing R] : PowerSeries R →+* PowerSeries R :=
  (expand (R := R) 2 (by decide)).toRingHom

private lemma dbl_X {R : Type*} [CommRing R] : dbl (X : PowerSeries R) = X^2 := expand_X ..
private lemma dbl_C {R : Type*} [CommRing R] (r : R) : dbl (C r) = C r := expand_C ..
private lemma coeff_dbl {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff (2*n) (dbl F) = coeff n F := coeff_expand_mul ..
private lemma coeff_dbl_odd {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) (hn : ¬2∣n) :
    coeff n (dbl F) = 0 := coeff_expand_of_not_dvd 2 (by decide) F hn

/-- Substitution (s,t) ↦ (s²,t²) on the iterated formal series ring. -/
noncomputable def both : FPS2 →+* FPS2 :=
  (dbl (R := FPS)).comp (map (dbl (R := ℚ)))

private theorem both_X : both X = X^2 := by simp [both,dbl_X]
private theorem both_Y : both Y = Y^2 := by simp [both,Y,dbl_X,dbl_C]

private theorem flip_both (F : FPS2) : rescale (-1:FPS) (both F) = both F := by
  ext1 m
  rw [coeff_rescale]
  by_cases hm : 2 ∣ m
  · obtain ⟨k,rfl⟩ := hm
    simp [pow_mul]
  · have z : coeff m (both F) = 0 := coeff_dbl_odd _ _ hm
    simp [z]

private theorem flip_Y : rescale (-1:FPS) Y = Y := by
  ext1 n
  cases n <;> simp [Y]

private theorem lifted_coeff (F : FPS2) (i j : ℕ) :
    coeff2 (Y*both F) (2*i) (2*j+1) = coeff2 F i j := by
  simp [coeff2,Y,both,coeff_C_mul,coeff_dbl,coeff_map]

private theorem regular : ((X:FPS2)^2-Y^2)*(1-X^2*Y^2) ≠ 0 := by
  apply mul_ne_zero
  · intro e
    have h := congrArg (constantCoeff : FPS2 →+* FPS) e
    simp [Y] at h
  · intro e
    have h := congrArg (constantCoeff : FPS2 →+* FPS) e
    simp [Y] at h

/-- Exact all-index extraction from the original antisymmetric kernel:
(s-t)(1-st)G=√(1-s²)√(1-t²)−(1-st). -/
theorem original_even_odd {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ) :
    coeff2 G (2*i) (2*j+1) = c i j := by
  let σ := rescale (-1:FPS)
  have hm : (X+Y)*(1+X*Y)*(-σ G) = both AX * both AY - (1+X*Y) := by
    have h := congrArg σ hg
    simp only [map_mul,map_sub,map_one,flip_both,σ,rescale_neg_one_X,flip_Y] at h
    dsimp [σ]
    linear_combination h
  have e := project_even_odd X Y (both AX) (both AY) G (-σ G) hg hm
  have eb := congrArg both kernel_identity
  simp only [map_mul,map_sub,map_add,map_one,both_X,both_Y] at eb
  have lifted : G+σ G = 2*(Y*both kernel) := by
    apply mul_left_cancel₀ regular
    linear_combination e - 2*Y*eb
  rw [two_mul] at lifted
  have atcoef := congrArg (fun F : FPS2 => coeff2 F (2*i) (2*j+1)) lifted
  have addc (F H : FPS2) : coeff2 (F+H) (2*i) (2*j+1) =
      coeff2 F (2*i) (2*j+1) + coeff2 H (2*i) (2*j+1) := by simp [coeff2]
  have flipc : coeff2 (σ G) (2*i) (2*j+1) = coeff2 G (2*i) (2*j+1) := by
    simp [coeff2,σ,pow_mul]
  rw [addc,addc,flipc,lifted_coeff] at atcoef
  have k : coeff2 kernel i j = c i j := by simp [coeff2,kernel]
  linarith

theorem original_hucht_entries {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ) :
    coeff2 G (2*i) (2*j+1) =
      -(w i*((i:ℚ)+1/4) * ((2*(j:ℚ)+1)*w j) / (((i:ℚ)+1/4)^2-((j:ℚ)+3/4)^2)) :=
  (original_even_odd hg i j).trans (c_hucht i j)

theorem both_AX_squared : (both AX)^2 = 1-X^2 := by
  have e : AX^2 = 1-X := by
    simpa [AX] using congrArg (map (C : ℚ →+* FPS)) A_squared
  simpa [both_X] using congrArg both e

theorem both_AY_squared : (both AY)^2 = 1-Y^2 := by
  have e : AY^2 = 1-Y := by simpa [AY,Y] using congrArg (C : FPS →+* FPS2) A_squared
  simpa [both_Y] using congrArg both e

/-- The removable formal quotient exists, including at the origin and the diagonal. -/
theorem original_exists : ∃ G : FPS2, (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y) := by
  let U : FPS2 := both AX * both AY
  let V : FPS2 := 1-X*Y
  have U2 : U^2 = (1-X^2)*(1-Y^2) := by simp [U,mul_pow,both_AX_squared,both_AY_squared]
  have norm : (U-V)*(U+V) = -(X-Y)^2 := by dsimp [V]; linear_combination U2
  have fold0 (F : FPS2) : constantCoeff (constantCoeff (both F)) = constantCoeff (constantCoeff F) := by
    simp only [← coeff_zero_eq_constantCoeff]
    change coeff (2*0) (coeff (2*0) (dbl ((map dbl) F))) = coeff 0 (coeff 0 F)
    rw [coeff_dbl,coeff_map,coeff_dbl]
  have AX0 : constantCoeff (constantCoeff AX) = 1 := by
    simp only [← coeff_zero_eq_constantCoeff]
    change coeff 0 (coeff 0 ((map C) A)) = 1
    rw [coeff_map]; simp [A,a]
  have AY0 : constantCoeff (constantCoeff AY) = 1 := by simp [AY]
  have uv : IsUnit (V*(U+V)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    norm_num [U,V,fold0,AX0,AY0]
  obtain ⟨z, hz⟩ := uv
  refine ⟨-(X-Y)*(↑(z⁻¹) : FPS2),?_⟩
  change (X-Y)*V*(-(X-Y)*(↑(z⁻¹) : FPS2))=U-V
  calc
    _ = (U-V)*((z : FPS2)*(↑(z⁻¹) : FPS2)) := by rw [hz]; linear_combination -(V*(↑(z⁻¹) : FPS2))*norm
    _ = _ := by simp

end HuchtKernel
#print axioms HuchtKernel.original_hucht_entries
#print axioms HuchtKernel.original_exists
