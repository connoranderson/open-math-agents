import OMAStatements.S_mo_286152

namespace OMA.S_mo_286152
open Finset Submodule
open scoped InnerProductSpace
/- The first fifteen coordinates are three copies of the vertex space of K₅.
   The last ten are its unordered edges. The five vectors v form a regular
   simplex centered at zero. For a fixed i, the five vectors w i j have the
   same Gram matrix as that simplex and lie in its orthogonal complement.
   The edge coordinates are symmetric in i,j, and w i i is the common ψ. -/
private abbrev ZVec := Coord → ℤ
private def coeff (k : Fin 3) : ℤ := if k=0 then 4 else 2
private def psiZ : ZVec
  | .inl (k,_) => 2*coeff k
  | .inr _ => 0
private def vZ (i : Fin 5) : ZVec
  | .inl (k,j) => coeff k * (if i=j then 4 else -1)
  | .inr _ => 0
private def edge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
private def wZ (i j : Fin 5) : ZVec := if i=j then psiZ else fun a =>
  match a with
  | .inl (k,_) => -(coeff k / 2)
  | .inr e =>
    let l := edge e
    let a := i=l.1 ∨ i=l.2
    let b := j=l.1 ∨ j=l.2
    if a ∧ b then 15 else if a ∨ b then -5 else 5
private def dotZ (a b : ZVec) : ℤ := ∑ j,a j*b j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private lemma gram_integer :
    (∀ i j k : Fin 5, dotZ (vZ j) (vZ k)=dotZ (wZ i j) (wZ i k)) ∧
    (∀ i j k : Fin 5, dotZ (vZ j) (wZ i k)=0) ∧
    (∀ i j k, wZ i j k=wZ j i k) ∧
    (∀ k, (∑ i,vZ i k)=0) := by decide +kernel

private def embed (z : ZVec) : H := WithLp.toLp 2 (fun k => (z k : ℂ))
private def ψ : H := embed psiZ
private def v (i : Fin 5) : H := embed (vZ i)
private def w (i j : Fin 5) : H := embed (wZ i j)

private lemma inner_embed (a b : ZVec) : ⟪embed a,embed b⟫_ℂ = (dotZ a b : ℂ) := by
  simp [PiLp.inner_apply,embed,dotZ,mul_comm]

private lemma gram (i j k : Fin 5) :
    ⟪v j,v k⟫_ℂ = ⟪w i j,w i k⟫_ℂ ∧ ⟪v j,w i k⟫_ℂ=0 := by
  simp only [v,w,inner_embed,gram_integer.1 i j k,gram_integer.2.1 i j k,Int.cast_zero,and_self]
private lemma w_diag (i : Fin 5) : w i i=ψ := by simp [w,ψ,wZ]
private lemma w_symm (i j : Fin 5) : w i j=w j i := by
  exact congrArg embed (funext (gram_integer.2.2.1 i j))
private lemma ψ_nonzero : ψ≠0 := by
  intro h
  have he := congrArg (fun x : H => x (Sum.inl (0,0))) h
  norm_num [ψ,embed,psiZ,coeff] at he
private lemma sum_v : ∑ i,v i=0 := by
  ext j
  have h := congrArg (fun a : ℤ => (a:ℂ)) (gram_integer.2.2.2 j)
  simpa [v,embed] using h
end OMA.S_mo_286152

namespace OMA.S_mo_286152
open Finset
private lemma integer_eigen : ∀ (n : ℕ) (Q : Fin n → Op) (x : H) (c : ℂ),
    x ≠ 0 → (∀ i y, Q i (Q i y)=Q i y) →
    (∀ i j y, Q i (Q j y)=Q j (Q i y)) →
    (∑ i,Q i x) = c • x → ∃ k : ℕ, c=k
  | 0,_,x,c,hx,_,_,he => by
    have hzero : c • x = 0 := by simpa using he.symm
    exact ⟨0,by simpa using (smul_eq_zero.mp hzero).resolve_right hx⟩
  | n+1,Q,x,c,hx,hi,hc,he => by
    let T : Fin n → Op := fun j => Q j.succ
    have hid (i : Fin n) (y : H) : T i (T i y)=T i y := hi i.succ y
    have hcd (i j : Fin n) (y : H) : T i (T j y)=T j (T i y) := hc i.succ j.succ y
    rw [Fin.sum_univ_succ] at he
    by_cases hz : Q 0 x=0
    · exact integer_eigen n T x c hx hid hcd (by simpa only [hz,zero_add] using he)
    · have h := congrArg (Q 0) he
      simp only [map_add,map_sum,map_smul,hi,hc 0] at h
      have he' : (∑ j,T j (Q 0 x))=(c-1) • (Q 0 x) := by
        change (∑ j : Fin n,Q j.succ (Q 0 x))=_
        rw [sub_smul,one_smul]
        exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
      obtain ⟨k,hk⟩ := integer_eigen n T (Q 0 x) (c-1) hz hid hcd he'
      exact ⟨k+1,by push_cast; linear_combination hk⟩
end OMA.S_mo_286152

namespace OMA.S_mo_286152
open Finset Submodule
open scoped InnerProductSpace
private noncomputable def K (i : Fin 5) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range (fun j => v j-w i j))
private noncomputable def P (i : Fin 5) : Op := (K i).starProjection

private lemma maps (i j : Fin 5) :
    P i (v j)=(1/2:ℂ) • (v j-w i j) ∧ P i (w i j)=(1/2:ℂ) • (w i j-v j) := by
  have hd : v j-w i j ∈ K i := Submodule.subset_span (Set.mem_range_self j)
  have hle : K i ≤ (ℂ ∙ (v j+w i j))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change v k-w i k ∈ (ℂ ∙ (v j+w i j))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,inner_add_left,inner_add_left,
      (gram i j k).1,(gram i j k).2,inner_eq_zero_symm.mp (gram i k j).2]
    abel
  have ho : v j+w i j ∈ (K i)ᗮ := by
    apply ((K i).mem_orthogonal' _).2
    intro y hy
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) (hle hy)
  have hdiff : P i (v j-w i j)=v j-w i j := Submodule.starProjection_eq_self_iff.mpr hd
  have hsum : P i (v j+w i j)=0 := ((K i).starProjection_apply_eq_zero_iff).mpr ho
  rw [map_sub] at hdiff
  rw [map_add] at hsum
  constructor
  · linear_combination (norm := module) (1/2:ℂ) • hsum + (1/2:ℂ) • hdiff
  · linear_combination (norm := module) (1/2:ℂ) • hsum - (1/2:ℂ) • hdiff

private lemma maps_psi (i : Fin 5) : P i ψ=(1/2:ℂ) • (ψ-v i) := by
  simpa only [w_diag] using (maps i i).2

private lemma commute_on (i j : Fin 5) (y : H) (hy : y∈ℂ ∙ ψ) :
    P i (P j y)=P j (P i y) := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp only [map_smul,maps_psi,map_sub,(maps i j).1,(maps j i).1]
  rw [w_symm j i]
  module

private lemma no_extension :
    ¬∃ Q : Fin 5 → Op, (∀ i,IsIdempotentElem (Q i)) ∧
        (∀ i, ∀ y∈ℂ ∙ ψ,Q i y=P i y) ∧ (∀ i j,Commute (Q i) (Q j)) := by
  rintro ⟨Q,hi,ha,hc⟩
  have he : (∑ i,Q i ψ)=(5/2:ℂ) • ψ := by
    simp_rw [fun i => ha i ψ (Submodule.mem_span_singleton_self _),maps_psi]
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,sum_v,sub_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin]
    module
  obtain ⟨k,hk⟩ := integer_eigen 5 Q ψ (5/2) ψ_nonzero
    (fun i y => congrArg (fun f : Op => f y) (hi i).eq)
    (fun i j y => congrArg (fun f : Op => f y) (hc i j).eq) he
  have hreal := congrArg Complex.re hk
  norm_num at hreal
  have hnat : 5=2*k := by exact_mod_cast (show (5:ℝ)=2*(k:ℝ) by linarith)
  omega
end OMA.S_mo_286152

open OMA.S_mo_286152
theorem OMA.solution : type_of% @OMA.S_mo_286152.main :=
  ⟨ψ,P,ψ_nonzero,fun i => isStarProjection_starProjection (U:=K i),commute_on,no_extension⟩
