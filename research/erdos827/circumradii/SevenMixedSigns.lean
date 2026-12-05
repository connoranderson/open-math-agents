import SevenMixedPool
import SignedTransfer
import GPEightTransfer

/-! A unit quartet has four singly represented squares and an odd number of negative representatives. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii
namespace SharpHyperbola.Mixed
noncomputable def tag (T : Finset ℝ) (x : ℝ) : Fin 4 :=
  if Real.sqrt x∈T then if -Real.sqrt x∈T then 0 else 2 else 3

theorem tag_sq {T : Finset ℝ} {t : ℝ} (ht : t∈T) (nz : t≠0) :
    tag T (t^2)=if -t∈T then 0 else if 0<t then 2 else 3 := by
  rw [tag,Real.sqrt_sq_eq_abs]
  by_cases p : 0<t
  · simp [abs_of_pos p,p,ht]
  · have n : t<0 := lt_of_le_of_ne (le_of_not_gt p) nz
    simp [abs_of_neg n,p,ht]

theorem tag_ne_one (T : Finset ℝ) (x : ℝ) : tag T x≠1 := by
  unfold tag; split <;> first | (split <;> decide) | decide

theorem fiber_card {T : Finset ℝ} (nz : ∀t∈T,t≠0) {x : ℝ} (hx : x∈ConicSigns.squares T) :
    (T.filter (fun t => t^2=x)).card=if tag T x=0 then 2 else 1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have nn : z≠-z := by intro h; exact nz _ hz (by linarith)
  by_cases opp : -z∈T
  · have ident : T.filter (fun t => t^2=z^2)={z,-z} := by
      ext t
      simp only [mem_filter,mem_insert,mem_singleton,sq_eq_sq_iff_eq_or_eq_neg]
      exact ⟨And.right,fun h => ⟨h.elim (fun e => e ▸ hz) (fun e => e ▸ opp),h⟩⟩
    simp [ident,tag_sq hz (nz _ hz),opp,nn]
  · have ident : T.filter (fun t => t^2=z^2)={z} := by
      ext t
      simp only [mem_filter,mem_singleton,sq_eq_sq_iff_eq_or_eq_neg]
      exact ⟨fun ⟨h,m⟩ => m.resolve_right (fun e => opp (e ▸ h)),fun e => ⟨e ▸ hz,Or.inl e⟩⟩
    simp only [ident,card_singleton,tag_sq hz (nz _ hz),if_neg opp]
    split <;> rfl

theorem tag_size (T : Finset ℝ) (nz : ∀t∈T,t≠0) :
    (ConicSigns.squares T).card + (cell (ConicSigns.squares T) (tag T) 0).card=T.card := by
  have count := card_eq_sum_card_fiberwise (s:=T) (t:=ConicSigns.squares T) (f:=fun z : ℝ => z^2)
    (fun _ hz => mem_image_of_mem _ hz)
  rw [count]
  calc
    _ = ∑ x∈ConicSigns.squares T, (1+(if tag T x=0 then 1 else 0)) := by simp [sum_add_distrib,cell]
    _ = _ := sum_congr rfl (fun x hx => by rw [fiber_card nz hx];split <;> rfl)

theorem tag_single {T : Finset ℝ} (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) {a b c d : ℝ}
    (ma : a∈T) (mb : b∈T) (mc : c∈T) (md : d∈T)
    (ab : a^2≠b^2) (ac : a^2≠c^2) (ad : a^2≠d^2) (bc : b^2≠c^2) (bd : b^2≠d^2) (cd : c^2≠d^2)
    (unit : a^2*b^2*c^2*d^2=1) :
    a*b*c*d = -1 ∧ -a∉T ∧ -b∉T ∧ -c∉T ∧ -d∉T := by
  have square : (a*b*c*d)^2=(1:ℝ)^2 := by simpa only [mul_pow,one_pow] using unit
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp square).resolve_left
    (ConicSigns.exclude_one nz gp ma mb mc md ab ac ad bc bd cd)
  refine ⟨neg,?_,?_,?_,?_⟩
  · intro h
    exact ConicSigns.exclude_one nz gp h mb mc md (by simpa using ab) (by simpa using ac) (by simpa using ad)
      bc bd cd (by linear_combination -neg)
  · intro h
    exact ConicSigns.exclude_one nz gp ma h mc md (by simpa using ab) ac ad (by simpa using bc)
      (by simpa using bd) cd (by linear_combination -neg)
  · intro h
    exact ConicSigns.exclude_one nz gp ma mb h md ab (by simpa using ac) ad (by simpa using bc)
      bd (by simpa using cd) (by linear_combination -neg)
  · intro h
    exact ConicSigns.exclude_one nz gp ma mb mc h ab ac (by simpa using ad) bc (by simpa using bd)
      (by simpa using cd) (by linear_combination -neg)
end SharpHyperbola.Mixed
