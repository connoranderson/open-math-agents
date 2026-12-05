import OriginalKernel

open PowerSeries
namespace HuchtKernel

private theorem eq2 {F G : FPS2} (h : ∀ i j, coeff2 F i j = coeff2 G i j) : F=G :=
  PowerSeries.ext fun i => PowerSeries.ext fun j => h i j

private theorem coeff2_mul (F G : FPS2) (i j : ℕ) :
    coeff2 (F*G) i j =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j,
        coeff2 F p.1 q.1 * coeff2 G p.2 q.2 := by
  simp only [coeff2,coeff_mul,map_sum]

private noncomputable def trF (F : FPS2) : FPS2 := mk fun i => mk fun j => coeff2 F j i
private theorem co_tr (F : FPS2) (i j : ℕ) : coeff2 (trF F) i j = coeff2 F j i := by
  simp [trF,coeff2]

noncomputable def swap : FPS2 →+* FPS2 where
  toFun := trF
  map_zero' := eq2 fun i j => by simp [coeff2,trF]
  map_one' := eq2 fun i j => by cases i <;> cases j <;> simp [trF,coeff2,coeff_one]
  map_add' F G := eq2 fun i j => by simp [trF,coeff2]
  map_mul' F G := eq2 fun i j => by simp only [co_tr,coeff2_mul]; rw [Finset.sum_comm]

private theorem swapped (F : FPS2) (i j : ℕ) : coeff2 (swap F) i j = coeff2 F j i := co_tr ..
private theorem swap_X : swap X = Y := by
  apply eq2; intro i j; rw [swapped]
  cases i <;> cases j <;> simp [coeff2,Y,coeff_C,coeff_X]
  split_ifs <;> simp_all
private theorem swap_Y : swap Y = X := by
  apply eq2; intro i j
  rw [swapped,←swap_X,swapped]

private theorem both_coeff (F : FPS2) (i j : ℕ) :
    coeff2 (both F) i j = if 2∣i ∧ 2∣j then coeff2 F (i/2) (j/2) else 0 := by
  simp only [coeff2,both,RingHom.comp_apply]
  change coeff j (coeff i ((expand 2 (by decide)) ((map (expand (R:=ℚ) 2 (by decide)).toRingHom) F))) = _
  rw [coeff_expand]
  split_ifs with a b
  all_goals simp_all [coeff_map,coeff_expand]

private theorem swap_both (F : FPS2) : swap (both F) = both (swap F) := by
  apply eq2; intro i j
  rw [swapped,both_coeff,both_coeff,swapped]
  simp [and_comm]

private theorem swap_AX : swap AX = AY := by
  apply eq2; intro i j; rw [swapped]
  cases i <;> cases j <;> simp [coeff2,AX,AY,coeff_map,coeff_C]

private theorem swap_AY : swap AY = AX := by
  apply eq2; intro i j; rw [swapped,←swap_AX,swapped]

theorem original_skew {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) :
    swap G = -G := by
  have hs := congrArg swap hg
  simp only [map_mul,map_sub,map_one,swap_X,swap_Y,swap_both,swap_AX,swap_AY] at hs
  have non : (X-Y)*(1-X*Y) ≠ (0:FPS2) := by
    apply mul_ne_zero <;> intro h
    all_goals have e := congrArg (constantCoeff : FPS2 →+* FPS) h
    all_goals simp [Y] at e
  apply mul_left_cancel₀ non
  linear_combination hg - hs

theorem original_odd_even {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ) :
    coeff2 G (2*j+1) (2*i) = -c i j := by
  rw [←swapped,original_skew hg]
  simp [coeff2, ← original_even_odd hg i j]

private noncomputable def parity : FPS2 →+* FPS2 :=
  (rescale (-1:FPS)).comp (map (rescale (-1:ℚ)))

private theorem parity_coeff (F : FPS2) (i j : ℕ) :
    coeff2 (parity F) i j = (-1 : ℚ)^(i+j)*coeff2 F i j := by
  have scalar : (-1:FPS)^i = C ((-1:ℚ)^i) := by simp
  change coeff j (coeff i ((rescale (-1 : FPS)) ((map (rescale (-1 : ℚ))) F))) = _
  rw [coeff_rescale,scalar,coeff_C_mul,coeff_map,coeff_rescale,pow_add]
  unfold coeff2
  ring

private theorem parity_both (F : FPS2) : parity (both F) = both F := by
  apply eq2; intro i j
  rw [parity_coeff,both_coeff]
  split_ifs with h
  · obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := h
    simp [pow_add,pow_mul]
  · simp

private theorem parity_X : parity X = -X := by simp [parity]
private theorem parity_Y : parity Y = -Y := by
  unfold parity Y
  rw [RingHom.comp_apply, map_C, rescale_neg_one_X, map_neg, map_neg]
  congr 1
  ext1 n
  cases n <;> simp

theorem original_same_parity {G : FPS2}
    (hg : (X-Y)*(1-X*Y)*G = both AX * both AY - (1-X*Y)) (i j : ℕ)
    (even : Even (i+j)) : coeff2 G i j = 0 := by
  have hs := congrArg parity hg
  simp only [map_mul,map_sub,map_one,parity_X,parity_Y,parity_both] at hs
  have non : (X-Y)*(1-X*Y) ≠ (0:FPS2) := by
    apply mul_ne_zero <;> intro h
    all_goals have e := congrArg (constantCoeff : FPS2 →+* FPS) h
    all_goals simp [Y] at e
  have neg : parity G = -G := by
    apply mul_left_cancel₀ non
    linear_combination hg - hs
  have e := congrArg (fun F => coeff2 F i j) neg
  rw [parity_coeff,even.neg_one_pow,one_mul] at e
  have : coeff2 (-G) i j = -coeff2 G i j := by simp [coeff2]
  linarith

end HuchtKernel
#print axioms HuchtKernel.original_odd_even
#print axioms HuchtKernel.original_same_parity
