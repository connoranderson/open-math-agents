import OMAStatements.S_mo_393199

namespace OMA.S_mo_393199
open Matrix Polynomial
open scoped Polynomial

private lemma upper_unit_block_det {n : ℕ} (P T Q : Matrix (Fin n) (Fin n) ℝ) :
    (fromBlocks P (-1) T Q).det = (T+Q*P).det := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  let K := fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) I (-I) 0
  let L := fromBlocks I (0 : Matrix (Fin n) (Fin n) ℝ) I I
  have hL : L.det=1 := by simp [L,I]
  have hKL : K*L=fromBlocks I I (-I) (0 : Matrix (Fin n) (Fin n) ℝ) := by simp [K,L,I,fromBlocks_multiply]
  have h := congrArg Matrix.det hKL
  rw [det_mul,hL,mul_one] at h
  have hk : K.det=1 := by simpa [I] using h
  have he : fromBlocks P (-1) T Q * K = fromBlocks I P (-Q) T := by simp [K,I,fromBlocks_multiply]
  have hg := congrArg Matrix.det he
  rw [det_mul,hk,mul_one] at hg
  simpa [I] using hg

private lemma block_eval {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) (e t : ℝ) :
    (block A B C e).charpoly.eval t =
      (e • C + (Matrix.scalar (Fin n) t - B) * (Matrix.scalar (Fin n) t - (A-e • 1))).det := by
  rw [eval_charpoly]
  have h : Matrix.scalar (Fin n ⊕ Fin n) t - block A B C e =
      fromBlocks (Matrix.scalar (Fin n) t-(A-e • 1)) (-1) (e • C) (Matrix.scalar (Fin n) t-B) := by
    ext (i|i) (j|j) <;> simp [block,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.fromBlocks]
  rw [h,upper_unit_block_det]

private def matA : Matrix (Fin 2) (Fin 2) ℝ := !![1,12;0,0]
private noncomputable def matB : Matrix (Fin 2) (Fin 2) ℝ := !![0,-(1/2);-(1/2),0]

private lemma sample_signs (e : ℝ) :
    let p := (block matA matB 1 e).charpoly
    p.eval 1 = e*(15*e-17)/4 ∧ p.eval (-1)=(6-21*e-e^2)/4 := by
  dsimp only
  constructor <;> rw [block_eval,det_fin_two] <;>
    norm_num [matA,matB,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.scalar_apply,
      Matrix.diagonal_apply,Matrix.one_apply] <;> ring

end OMA.S_mo_393199
namespace OMA.S_mo_393199
open Matrix Polynomial Filter Set
open scoped Polynomial Topology

private lemma root_right (p : ℝ[X]) (hd : 0<p.degree) (hl : 0≤p.leadingCoeff)
    (hs : p.eval 1<0) : ∃ x : ℝ, 1<x ∧ p.IsRoot x := by
  have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hd hl
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (1:ℝ)).and (ht (Ioi_mem_atTop (0:ℝ)))).exists
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo hb.le p.continuous.continuousOn ⟨hs,hb'⟩
  exact ⟨x,hx.1,hz⟩

private lemma unstable_all (e : ℝ) (he : 0<e) :
    ∃ x : ℝ, 1 < |x| ∧ (block matA matB 1 e).charpoly.IsRoot x := by
  let p := (block matA matB 1 e).charpoly
  have h := sample_signs e
  have hn : p.natDegree=4 := by simp [p]
  have hd : 0<p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hl : p.leadingCoeff=1 := (block matA matB 1 e).charpoly_monic
  by_cases hs : e≤1
  · have hneg : p.eval 1<0 := by
      rw [show p.eval 1=_ from h.1]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (by linarith)) (by norm_num)
    obtain ⟨x,hx,hz⟩ := root_right p hd (by simp [hl]) hneg
    exact ⟨x,by simpa [abs_of_pos (by linarith only [hx] : 0<x)] using hx,hz⟩
  · have hneg : (p.comp (-X)).eval 1 < 0 := by
      rw [eval_comp]; simp only [eval_neg, eval_X]; rw [show p.eval (-1)=_ from h.2]; nlinarith only [lt_of_not_ge hs,sq_nonneg e]
    obtain ⟨x,hx,hz⟩ := root_right (p.comp (-X)) (by simpa using hd)
      (by norm_num [comp_neg_X_leadingCoeff_eq,hl,hn]) hneg
    exact ⟨-x,by rw [abs_neg,abs_of_pos (by linarith only [hx] : 0<x)]; exact hx,by simpa only [IsRoot,eval_comp,eval_neg,eval_X] using hz⟩

private lemma input_conditions : matA.charpoly=X*(X-1) ∧
    matB.charpoly=(X-C (1/2))*(X+C (1/2)) := by
  constructor <;> rw [charpoly_fin_two] <;> norm_num [trace_fin_two,det_fin_two,matA,matB]
  · ring
  · have h : C (-(1/2:ℝ)*(1/2)) = -(C (1/2:ℝ)*C (1/2:ℝ)) := by simp
    norm_num at h
    linear_combination -h

end OMA.S_mo_393199

open OMA.S_mo_393199 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393199.main) := by
  intro H
  obtain ⟨hA,hB⟩ := input_conditions
  have hm : matA.charpoly.rootMultiplicity 1=1 := by
    rw [hA,show (X-1 : ℝ[X])=X-C (1:ℝ) by simp,
      rootMultiplicity_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero (1:ℝ))),
      rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero (by simp [IsRoot])]
  have ha (z : ℂ) (hz : aeval z matA.charpoly=0) (hn : z≠1) : ‖z‖<1 := by
    rw [hA] at hz
    simp [hn,sub_eq_zero] at hz
    simp [hz]
  have hb : stable matB := by
    intro z hz
    rw [hB] at hz
    simp only [map_mul,map_add,map_sub,aeval_X,aeval_C,mul_eq_zero] at hz
    rcases hz with h | h
    · have he : z=(1/2:ℂ) := by simpa using sub_eq_zero.mp h
      norm_num [he,norm_div]
    · have he : z=-(1/2:ℂ) := by simpa using eq_neg_of_add_eq_zero_left h
      norm_num [he,norm_div]
  obtain ⟨δ,hδ,hstab⟩ := H 2 matA matB 1 hm ha hb Matrix.PosSemidef.one (Commute.one_right _)
  obtain ⟨x,hx,hz⟩ := unstable_all (δ/2) (by positivity)
  have hz' : aeval (x:ℂ) (block matA matB 1 (δ/2)).charpoly = 0 := by
    change aeval (algebraMap ℝ ℂ x) _ = 0
    rw [aeval_algebraMap_apply_eq_algebraMap_eval,hz.eq_zero,map_zero]
  have hh := hstab (δ/2) ⟨by positivity,by linarith⟩ x hz'
  exact (not_lt_of_ge hx.le) (by simpa using hh)
