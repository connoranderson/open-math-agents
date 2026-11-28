import OMAStatements.S_mo_178758
import Mathlib

/-!
# Extremal sum of chord distances on the circle

John Jiang's MathOverflow 178758 asks for a proof that a regular polygon
maximizes the unordered sum of Euclidean chord lengths. The inequality is
classical (László Fejes Tóth, *On the sum of distances determined by a
pointset*, 1956, DOI 10.1007/BF02020534). We formalize the cyclic Jensen
argument that Jiang credits to Simon Rubinstein in
https://math.stackexchange.com/a/903605. We also evaluate the extremal sum
and prove equality forces a regular polygon up to rotation and permutation.
-/

namespace OMA.S_mo_178758
noncomputable section
open Real Finset

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I*(x:ℂ))
theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  simp [phase,Complex.exp_add,mul_add]
theorem phase_period (x : ℝ) : phase (x+2*Real.pi) = phase x := by
  rw [phase_add]
  have he : phase (2*Real.pi)=1 := by
    simp [phase,mul_comm Complex.I,Complex.exp_two_pi_mul_I]
  rw [he,mul_one]
theorem phase_norm (x : ℝ) : ‖phase x‖=1 := by simp [phase,Complex.norm_exp]
def spacing (n : ℕ) : ℝ := 2*Real.pi/n
def gap {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i d : Fin n) : ℝ :=
  (a (i+d) - spacing n*(i+d).val) - (a i - spacing n*i.val) + spacing n*d.val

theorem gap_cases {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i d : Fin n) :
    gap a i d = if i.val+d.val < n then a (i+d)-a i else a (i+d)-a i + 2*Real.pi := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  dsimp [gap]
  split_ifs with h
  · rw [show (i+d).val=i.val+d.val by rw [Fin.val_add,Nat.mod_eq_of_lt h],Nat.cast_add]
    ring
  · have h' : n ≤ i.val+d.val := by omega
    have e : (i+d).val=i.val+d.val-n := by
      rw [Fin.val_add,Nat.mod_eq_sub_mod h',Nat.mod_eq_of_lt (by have := i.isLt;have := d.isLt;omega)]
    rw [e,Nat.cast_sub h',Nat.cast_add,spacing]
    field_simp
    ring

theorem gap_bounds {n : ℕ} [NeZero n] (a : Fin n → ℝ) (l : ℝ) (ha : Monotone a)
    (hb : ∀ i, l ≤ a i ∧ a i ≤ l+2*Real.pi) (i d : Fin n) : 0 ≤ gap a i d ∧ gap a i d ≤ 2*Real.pi := by
  rw [gap_cases]
  split_ifs with h
  · have hle : i ≤ i+d := by
      change i.val ≤ (i.val+d.val)%n
      rw [Nat.mod_eq_of_lt h]
      omega
    constructor <;> linarith [(hb i).1,(hb (i+d)).2,ha hle]
  · have hle : i+d ≤ i := by
      change (i.val+d.val)%n ≤ i.val
      have h' : n ≤ i.val+d.val := by omega
      rw [Nat.mod_eq_sub_mod h',Nat.mod_eq_of_lt (by have := i.isLt;have := d.isLt;omega)]
      have := d.isLt
      omega
    constructor <;> linarith [(hb (i+d)).1,(hb i).2,ha hle]

theorem gap_shift {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i d : Fin n) :
    phase (a (i+d)) = phase (gap a i d)*phase (a i) := by
  rw [←phase_add,gap_cases]
  split_ifs
  · rw [sub_add_cancel]
  · rw [show a (i+d)-a i+2*Real.pi+a i=a (i+d)+2*Real.pi by ring,phase_period]

theorem chord_gap {n : ℕ} [NeZero n] (a : Fin n → ℝ) (l : ℝ) (ha : Monotone a)
    (hb : ∀ i, l ≤ a i ∧ a i ≤ l+2*Real.pi) (i d : Fin n) :
    ‖phase (a (i+d))-phase (a i)‖ = 2*Real.sin (gap a i d/2) := by
  rw [show phase (a (i+d))-phase (a i) = (phase (gap a i d)-1)*phase (a i) by
    rw [gap_shift a i d,sub_mul,one_mul],norm_mul,phase_norm,mul_one]
  change ‖Complex.exp (Complex.I*(gap a i d:ℂ))-1‖=_
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_of_nonneg]
  have hu := gap_bounds a l ha hb i d
  exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.1],by linarith [hu.2]⟩)

theorem gap_sum {n : ℕ} [NeZero n] (a : Fin n → ℝ) (d : Fin n) :
    (∑ i : Fin n, gap a i d)=(n:ℝ)*(spacing n*d.val) := by
  let f (i : Fin n) := a i - spacing n*i.val
  have perm : (∑ i : Fin n, f (i+d))=∑ i, f i := Equiv.sum_comp (Equiv.addRight d) f
  change (∑ i : Fin n, (f (i+d)-f i+spacing n*d.val))=_
  rw [sum_add_distrib,sum_sub_distrib,perm,sub_self,zero_add]
  simp
end
end OMA.S_mo_178758

namespace OMA.S_mo_178758
noncomputable section
open Real Finset

theorem layer_chord_bound {n : ℕ} [NeZero n] (a : Fin n → ℝ) (l : ℝ) (ha : Monotone a)
    (hb : ∀ i, l ≤ a i ∧ a i ≤ l+2*Real.pi) (d : Fin n) :
    (∑ i : Fin n, ‖phase (a (i+d))-phase (a i)‖) ≤ 
      (n:ℝ)* (2*sin (spacing n*d.val/2)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let w := (n:ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr hn
  have hsum : (∑ _i : Fin n, w)=1 := by simp [w,hn.ne']
  have hm (i : Fin n) (_ : i∈(univ:Finset (Fin n))) : gap a i d/2 ∈ Set.Icc 0 Real.pi := by
    have h := gap_bounds a l ha hb i d
    constructor <;> linarith [h.1,h.2]
  have H := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (fun i _ => hw.le) hsum hm
  simp only [smul_eq_mul,←Finset.mul_sum,←Finset.sum_div,gap_sum] at H
  have he : w*((n:ℝ)*(spacing n*d.val)/2)=spacing n*d.val/2 := by
    dsimp [w];field_simp
  rw [he] at H
  simp_rw [chord_gap a l ha hb]
  rw [← Finset.mul_sum]
  have h' := mul_le_mul_of_nonneg_left H hn.le
  have hw1 : (n:ℝ)*w=1 := by simp [w,hn.ne']
  rw [←mul_assoc,hw1,one_mul] at h'
  linarith

theorem regular_layer {n : ℕ} [NeZero n] (d : Fin n) :
    (∑ i : Fin n, ‖phase (spacing n*(i+d).val)-phase (spacing n*i.val)‖) =
      (n:ℝ)*(2*sin (spacing n*d.val/2)) := by
  let a (i : Fin n) := spacing n*i.val
  have hs : 0 ≤ spacing n := by dsimp [spacing]; positivity
  have ha : Monotone a := fun i j hij => mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hs
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hb (i : Fin n) : 0 ≤ a i ∧ a i ≤ 0+2*Real.pi := by
    dsimp [a]
    refine ⟨mul_nonneg hs (by positivity),?_⟩
    have h := mul_le_mul_of_nonneg_left (show (i.val:ℝ) ≤ n by exact_mod_cast i.isLt.le) hs
    simpa [spacing,hn] using h
  have he (i : Fin n) : gap a i d = spacing n*d.val := by simp [a,gap]
  change (∑ i : Fin n, ‖phase (a (i+d))-phase (a i)‖)=_
  simp_rw [chord_gap a 0 ha hb,he]
  simp
end
end OMA.S_mo_178758


namespace OMA.S_mo_178758
noncomputable section
open Real Finset

private theorem pairs_perm {n : ℕ} (z : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    distanceSum (z ∘ e)=distanceSum z := by
  unfold distanceSum
  congr 1
  simp only [Function.comp_apply]
  have hs (i : Fin n) : (∑ j : Fin n, ‖z (e j)-z (e i)‖)=∑ j : Fin n, ‖z j-z (e i)‖ :=
    Equiv.sum_comp e (fun j => ‖z j-z (e i)‖)
  simp_rw [hs]
  exact Equiv.sum_comp e fun i => ∑ j, ‖z j-z i‖

private theorem cyclic_pairs {n : ℕ} [NeZero n] (z : Fin n → ℂ) :
    2*distanceSum z = ∑ d : Fin n, ∑ i : Fin n, ‖z (i+d)-z i‖ := by
  have hs (i : Fin n) : (∑ d : Fin n, ‖z (i+d)-z i‖) = ∑ j : Fin n, ‖z j-z i‖ :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => ‖z j-z i‖)
  calc
    2*distanceSum z = ∑ i : Fin n, ∑ j : Fin n, ‖z j-z i‖ := by unfold distanceSum;ring
    _ = ∑ i : Fin n, ∑ d : Fin n, ‖z (i+d)-z i‖ := by simp_rw [hs]
    _ = _ := Finset.sum_comm

theorem regular_max (n : ℕ) (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖=1) :
    distanceSum z ≤ distanceSum (regular n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let e := Tuple.sort (fun i : Fin n => (z i).arg)
  let a (i : Fin n) := (z (e i)).arg
  have ha : Monotone a := Tuple.monotone_sort (fun i : Fin n => (z i).arg)
  have hb (i : Fin n) : -Real.pi ≤ a i ∧ a i ≤ -Real.pi+2*Real.pi := by
    exact ⟨(Complex.neg_pi_lt_arg _).le, by dsimp [a];linarith [Complex.arg_le_pi (z (e i))]⟩
  have hp (i : Fin n) : phase (a i)=z (e i) := by
    simpa [a,phase,hz,mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I (z (e i))
  have hr (i : Fin n) : phase (spacing n*i.val) = regular n i := by
    have h : spacing n*i.val=2*Real.pi*i.val/n := by unfold spacing;ring
    simp [phase,regular,h]
  have h := Finset.sum_le_sum (s:=univ) fun (d : Fin n) _ =>
    (layer_chord_bound a (-Real.pi) ha hb d).trans_eq (regular_layer d).symm
  simp_rw [hp,hr] at h
  change (∑ d : Fin n, ∑ i : Fin n, ‖(z ∘ e) (i+d)-(z ∘ e) i‖) ≤ _ at h
  rw [←cyclic_pairs,←cyclic_pairs,pairs_perm] at h
  linarith
/-- The extremal unordered sum of chord lengths, including the one-point case. -/
theorem regular_value (n : ℕ) (hn : 0 < n) :
    distanceSum (regular n) = n * Real.cot (Real.pi / (2*n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hone : (1:ℝ) ≤ n := by exact_mod_cast hn
  let t := Real.pi / (2*n)
  have ht : 0 < t := by dsimp [t];positivity
  have htp : t < Real.pi := by
    dsimp [t]
    apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)*n)).2
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hone Real.pi_pos.le]
  have hs := Real.sin_mul_sum_sin n (Real.pi/n) 0
  simp only [add_zero] at hs
  have hhalf : Real.pi / n / 2 = t := by dsimp [t];ring
  have htotal : (n:ℝ)*(Real.pi/n)/2=Real.pi/2 := by field_simp
  have hlast : ((n:ℝ)-1)*(Real.pi/n)/2=Real.pi/2-t := by dsimp [t];field_simp
  rw [hhalf,htotal,hlast,Real.sin_pi_div_two,Real.sin_pi_div_two_sub,one_mul] at hs
  have hsum : (∑ i ∈ Finset.range n, Real.sin (Real.pi/n*i))=Real.cot t := by
    rw [Real.cot_eq_cos_div_sin]
    exact (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi ht htp).ne').2 (by simpa [mul_comm] using hs)
  have hr (i : Fin n) : regular n i=phase (spacing n*i.val) := by
    have h : spacing n*i.val=2*Real.pi*i.val/n := by unfold spacing;ring
    simp [phase,regular,h]
  have H := cyclic_pairs (regular n)
  simp_rw [hr,regular_layer] at H
  have he (d : Fin n) : spacing n*d.val/2=Real.pi/n*d.val := by unfold spacing;ring
  simp_rw [he] at H
  rw [← Finset.mul_sum,← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i : ℕ => sin (Real.pi/n*i)) n,hsum] at H
  change distanceSum (regular n) = n * Real.cot t
  linarith

/-- At equality in one separation class, all forward angular gaps are equal. -/
private theorem gap_of_layer_eq {n : ℕ} [NeZero n]
    (a : Fin n → ℝ) (l : ℝ) (ha : Monotone a)
    (hb : ∀ i, l ≤ a i ∧ a i ≤ l + 2*Real.pi) (d : Fin n)
    (hh : (∑ i : Fin n, ‖phase (a (i+d))-phase (a i)‖) =
      (n:ℝ)*(2* Real.sin (spacing n*d.val/2))) :
    gap a 0 d = spacing n*d.val := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let w := (n:ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr hn
  have hsum : (∑ _i : Fin n, w)=1 := by simp [w,hn.ne']
  have hm (i : Fin n) (_ : i ∈ (univ:Finset (Fin n))) : gap a i d/2 ∈ Set.Icc 0 Real.pi := by
    have h := gap_bounds a l ha hb i d
    constructor <;> linarith [h.1,h.2]
  have E := strictConcaveOn_sin_Icc.map_sum_eq_iff (fun i _ => hw) hsum hm
  simp only [smul_eq_mul,←Finset.mul_sum,←Finset.sum_div,gap_sum] at E
  have he : w*((n:ℝ)*(spacing n*d.val)/2)=spacing n*d.val/2 := by
    dsimp [w];field_simp
  rw [he] at E
  simp_rw [chord_gap a l ha hb] at hh
  rw [← Finset.mul_sum] at hh
  have eq : Real.sin (spacing n*d.val/2) = w*(∑ i : Fin n, Real.sin (gap a i d/2)) := by
    dsimp [w]
    field_simp
    linarith
  have e := E.mp eq 0 (mem_univ _)
  linarith

/-- Every maximizing configuration is a rotation and permutation of the regular polygon. -/
theorem regular_unique (n : ℕ) (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖=1)
    (hmax : distanceSum z=distanceSum (regular n)) :
    ∃ (e : Equiv.Perm (Fin n)) (u : ℂ), ‖u‖=1 ∧ ∀ i, z (e i)=u*regular n i := by
  let : NeZero n := ⟨hn.ne'⟩
  let e := Tuple.sort (fun i : Fin n => (z i).arg)
  let a (i : Fin n) := (z (e i)).arg
  have ha : Monotone a := Tuple.monotone_sort (fun i : Fin n => (z i).arg)
  have hb (i : Fin n) : -Real.pi ≤ a i ∧ a i ≤ -Real.pi+2*Real.pi := by
    exact ⟨(Complex.neg_pi_lt_arg _).le, by dsimp [a];linarith [Complex.arg_le_pi (z (e i))]⟩
  have hp (i : Fin n) : phase (a i)=z (e i) := by
    simpa [a,phase,hz,mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I (z (e i))
  have hr (i : Fin n) : phase (spacing n*i.val) = regular n i := by
    have h : spacing n*i.val=2*Real.pi*i.val/n := by unfold spacing;ring
    simp [phase,regular,h]
  have H : (∑ d : Fin n, ∑ i : Fin n, ‖phase (a (i+d))-phase (a i)‖) =
      ∑ d : Fin n, (n:ℝ)*(2* Real.sin (spacing n*d.val/2)) := by
    simp_rw [←regular_layer,hp,hr]
    change (∑ d : Fin n, ∑ i : Fin n, ‖(z ∘ e) (i+d)-(z ∘ e) i‖)=_
    rw [←cyclic_pairs,←cyclic_pairs,pairs_perm,hmax]
  have heq := (Finset.sum_eq_sum_iff_of_le (fun (d : Fin n) _ =>
    layer_chord_bound a (-Real.pi) ha hb d)).mp H
  refine ⟨e,z (e 0),hz _,fun d => ?_⟩
  have hh := gap_of_layer_eq a _ ha hb d (heq d (mem_univ _))
  have hh' : a d-a 0=spacing n*d.val := by
    simpa [gap_cases,d.isLt] using hh
  rw [←hp,←hp,←hr,←phase_add]
  congr 1
  linarith

end
end OMA.S_mo_178758

theorem OMA.solution : type_of% @OMA.S_mo_178758.main := OMA.S_mo_178758.regular_max

