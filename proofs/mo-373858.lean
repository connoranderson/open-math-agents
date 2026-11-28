import OMAStatements.S_mo_373858

namespace OMA.S_mo_373858
open Finset
noncomputable section
private def d (i j : ℕ) : ℝ := i+j+1
private theorem dp (i j : ℕ) : 0 < d i j := by unfold d; positivity
private def r (i h : ℕ) : ℝ := ((i:ℝ)-h)/d i h
private theorem rn {i h : ℕ} (hi : i≠h) : r i h ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hi)) (dp i h).ne'
private def Q (s : Finset ℕ) (y : ℕ → ℝ) := ∑ i ∈ s, ∑ j ∈ s, y i*y j/d i j
private def L (s : Finset ℕ) (h : ℕ) (y : ℕ → ℝ) := ∑ j ∈ s, y j/d h j

private theorem pivot (s : Finset ℕ) (h : ℕ) (hs : h∉s) (y : ℕ → ℝ) :
    Q (insert h s) y = Q s (fun i => r i h*y i) +
      (y h + d h h*L s h y)^2/d h h := by
  have k (i j : ℕ) : y i*y j/d i j =
      (r i h*y i)*(r j h*y j)/d i j + d h h*(y i/d h i)*(y j/d h j) := by
    have hi := (dp i h).ne'
    have hj := (dp j h).ne'
    have hij := (dp i j).ne'
    have hhi := (dp h i).ne'
    have hhj := (dp h j).ne'
    unfold r d at *
    field_simp
    ring
  have residual : Q s y = Q s (fun i => r i h*y i) + d h h*(L s h y)^2 := by
    unfold Q L
    simp only [pow_two,← mul_assoc,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [k i j]
    ring
  have row : (∑ j ∈ s, y h*y j/d h j) = y h*L s h y := by
    unfold L
    simp only [Finset.mul_sum,mul_div_assoc]
  have col : (∑ i ∈ s, y i*y h/d i h) = y h*L s h y := by
    rw [←row]
    apply Finset.sum_congr rfl
    intro i _
    simp [d,add_comm (i:ℝ) h,mul_comm]
  calc
    Q (insert h s) y = y h*y h/d h h + y h*L s h y + (y h*L s h y + Q s y) := by
      simp only [Q,Finset.sum_insert hs,Finset.sum_add_distrib]
      rw [row,col]
    _ = _ := by
      rw [residual]
      field_simp [(dp h h).ne']
      ring

private theorem Qcongr (s : Finset ℕ) {u v : ℕ → ℝ} (h : ∀ j∈s, u j=v j) : Q s u=Q s v := by
  unfold Q
  exact Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => by rw [h i hi,h j hj]))

private theorem Lcongr (s : Finset ℕ) (h : ℕ) {u v : ℕ → ℝ} (he : ∀ j∈s, u j=v j) :
    L s h u=L s h v := by
  unfold L
  exact Finset.sum_congr rfl (fun i hi => by rw [he i hi])
end
end OMA.S_mo_373858

namespace OMA.S_mo_373858
open Finset
noncomputable section

private theorem pin (i : ℕ) (s : Finset ℕ) (hi : i∉s) (v : ℕ → ℝ)
    (hv : ∀ j∈insert i s, v j ≠ 0) :
    (∀ x : ℕ → ℝ, (v i*x i*(∏ j ∈ s, r i j))^2/d i i ≤
      Q (insert i s) (fun j => v j*x j)) ∧
    ∃ x : ℕ → ℝ, x i=1 ∧ Q (insert i s) (fun j => v j*x j) =
        (v i*(∏ j ∈ s, r i j))^2/d i i := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    constructor
    · intro x
      simp [Q,pow_two]
    · exact ⟨fun _ => 1,rfl,by simp [Q,pow_two]⟩
  | @insert h s hs ih =>
    have hin : i∉s := fun hmem => hi (mem_insert_of_mem hmem)
    have hih : i ≠ h := fun he => hi (he ▸ mem_insert_self h s)
    let t := insert i s
    have hht : h∉t := by simp [t,hs,hih.symm]
    have hset : insert i (insert h s) = insert h t := Finset.insert_comm ..
    let w (j : ℕ) := r j h*v j
    have hw (j : ℕ) (hj : j∈t) : w j ≠ 0 :=
      mul_ne_zero (rn (fun e => hht (e ▸ hj))) (hv j (hset ▸ mem_insert_of_mem hj))
    obtain ⟨low,⟨z,hzi,hz⟩⟩ := ih hin w hw
    have step (x : ℕ → ℝ) :
        Q (insert i (insert h s)) (fun j => v j*x j) =
        Q t (fun j => w j*x j) +
          (v h*x h+d h h*L t h (fun j => v j*x j))^2/d h h := by
      rw [hset,pivot t h hht]
      simp [w,mul_assoc]
    constructor
    · intro x
      have h₁ := low x
      rw [step,prod_insert hs]
      have h₂ : 0 ≤ (v h*x h+d h h*L t h (fun j => v j*x j))^2/d h h :=
        div_nonneg (sq_nonneg _) (dp h h).le
      calc
        _ = (w i*x i*(∏ j ∈ s,r i j))^2/d i i := by dsimp [w]; ring
        _ ≤ _ := le_trans h₁ (le_add_of_nonneg_right h₂)
    · let x := Function.update z h (-(d h h*L t h (fun j => v j*z j))/v h)
      have hvh := hv h (hset ▸ mem_insert_self ..)
      have hsame (j : ℕ) (hj : j∈t) : x j = z j :=
        Function.update_of_ne (show j≠h from fun he => hht (he ▸ hj)) ..
      have hx : x i=1 := (hsame i (mem_insert_self ..)).trans hzi
      refine ⟨x,hx,?_⟩
      rw [step,Qcongr t (v := fun j => w j*z j) (fun j hj => by rw [hsame j hj]),
        Lcongr t h (v := fun j => v j*z j) (fun j hj => by rw [hsame j hj]),hz,prod_insert hs]
      have hzero : v h*x h + d h h*L t h (fun j => v j*z j)=0 := by
        simp only [x,Function.update_self]
        field_simp
        ring
      rw [hzero]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero,w]
      ring
end
end OMA.S_mo_373858

namespace OMA.S_mo_373858
open Finset
noncomputable section
private def F (i : ℕ) : ℝ := i.factorial
private theorem fp (i : ℕ) : 0 < F i := by unfold F; exact_mod_cast Nat.factorial_pos i
private theorem fs (i : ℕ) : F (i+1) = ((i:ℝ)+1)*F i := by simp [F,Nat.factorial_succ]
private def b (m i : ℕ) := (F (m+i+1)/(F i*F (m-i)))^2 / d i i
private theorem bp (m i : ℕ) : 0 < b m i :=
  div_pos (sq_pos_of_pos (div_pos (fp _) (mul_pos (fp _) (fp _)))) (dp ..)
private theorem bsame (m : ℕ) : b m m = scale m := by
  rw [b,Nat.sub_self,show m+m+1=2*m+1 by omega,fs]
  have hn := (fp m).ne'
  have hd := (dp m m).ne'
  rw [show F 0=1 by norm_num [F]]
  unfold scale
  change _ = (2*(m:ℝ)+1)*(F (2*m)/F m)^2
  unfold d at *
  push_cast
  field_simp
  ring

private theorem prodLast (m : ℕ) : (∏ j ∈ range m, r m j) = (F m)^2/F (2*m) := by
  have hnum : (∏ j ∈ range m, ((m:ℝ)-j)) = F m := by
    change _ = (m.factorial:ℝ)
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply prod_congr rfl
    intro j hj
    rw [Nat.cast_sub (Nat.le_of_lt (mem_range.mp hj))]
  have hden : F m * (∏ j ∈ range m, d m j) = F (2*m) := by
    have h : m.factorial * (∏ j ∈ range m, (m+1+j)) = (2*m).factorial := by
      rw [←Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial,two_mul]
    unfold F d
    exact_mod_cast (by simpa [Nat.add_right_comm] using h :
      m.factorial * (∏ j ∈ range m, (m+j+1)) = (2*m).factorial)
  simp only [r,prod_div_distrib,hnum]
  have hD : (∏ j ∈ range m, d m j) ≠ 0 := (prod_pos (fun j _ => dp m j)).ne'
  field_simp [(fp (2*m)).ne',hD]
  rw [←hden]
  ring

private theorem bstep (m i : ℕ) (hi : i ≤ m) : b (m+1) i * (r i (m+1))^2 = b m i := by
  have h : m+1-i = (m-i)+1 := by omega
  rw [b,b,h,show m+1+i+1=(m+i+1)+1 by omega,fs (m+i+1),fs (m-i)]
  unfold r d
  push_cast [Nat.cast_sub hi]
  have h₁ : (i:ℝ) + (m+1) + 1 ≠ 0 := by positivity
  have h₂ : (i:ℝ)+i+1 ≠ 0 := by positivity
  have ht : (i:ℝ) ≤ m := by exact_mod_cast hi
  have h₃ : (m:ℝ)-i+1 ≠ 0 := by linarith
  field_simp [(fp i).ne',(fp (m-i)).ne',h₁,h₂,h₃]
  ring

private theorem diagProduct (m i : ℕ) (hi : i ≤ m) :
    b m i * ((1/F i)*(∏ j ∈ (range (m+1)).erase i, r i j))^2 = d i i := by
  induction m,hi using Nat.le_induction with
  | base =>
    rw [Finset.range_add_one,Finset.erase_insert (Finset.notMem_range_self),prodLast,bsame]
    change (2*(i:ℝ)+1)*(F (2*i)/F i)^2 * ((1/F i)*(F i^2/F (2*i)))^2 = _
    field_simp [(fp i).ne',(fp (2*i)).ne']
    unfold d
    ring
  | succ m hi ih =>
    have hne : m+1≠i := by omega
    rw [show range (m+1+1)=insert (m+1) (range (m+1)) from Finset.range_add_one,
      Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun h => Finset.notMem_range_self (Finset.mem_of_mem_erase h))]
    calc
      _ = (b (m+1) i * (r i (m+1))^2) *
            ((1/F i)*(∏ j ∈ (range (m+1)).erase i, r i j))^2 := by ring
      _ = _ := by rw [bstep m i hi,ih]
end
end OMA.S_mo_373858

namespace OMA.S_mo_373858
open Finset
noncomputable section

private theorem nearby (m i : ℕ) (hi : i < m) : b m i ≤ (3/4:ℝ)*b m (i+1) := by
  let q : ℝ := ((i:ℝ)+1)/(((m:ℝ)+i+2)*(m-i))
  have ht : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have hs : 0 < (m:ℝ)-i := by linarith
  have hmi : 0 < (m:ℝ)+i+2 := by positivity
  have hq : 0 ≤ q := (div_pos (by positivity) (mul_pos hmi hs)).le
  have hq' : q ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos hmi hs)).2
    have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℝ)-i by linarith) hmi.le
    nlinarith
  have hd' : d (i+1) (i+1) / d i i ≤ 3 := by
    apply (div_le_iff₀ (dp i i)).2
    simp only [d,Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have he : b m i = b m (i+1) * (q^2*(d (i+1) (i+1)/d i i)) := by
    have hdif : m-i = (m-(i+1))+1 := by omega
    unfold b
    rw [show m+(i+1)+1=(m+i+1)+1 by omega,fs (m+i+1),fs i,hdif,fs (m-(i+1))]
    dsimp [q]
    push_cast [Nat.cast_sub (show i+1 ≤ m by omega)]
    have h': (m:ℝ)-(i+1)+1 ≠ 0 := by linarith
    have h'' : (i:ℝ)+1 ≠ 0 := by positivity
    have h''' : (m:ℝ)+i+1+1 ≠ 0 := by positivity
    field_simp [(dp i i).ne',(dp (i+1) (i+1)).ne',(fp _).ne',
      hmi.ne',hs.ne',h',h'',h''']
    ring
  rw [he,mul_comm (3/4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (bp ..).le
  calc
    _ ≤ (1/2:ℝ)^2*3 := mul_le_mul (pow_le_pow_left₀ hq hq' 2) hd'
      (div_nonneg (dp ..).le (dp ..).le) (by norm_num)
    _ = _ := by norm_num

private theorem sumB (m : ℕ) : (∑ i ∈ range (m+1), b m i) ≤ 4*scale m := by
  have h (j : ℕ) (hj : j ≤ m) : (∑ i ∈ range (j+1), b m i) ≤ 4*b m j := by
    induction j with
    | zero => simp; linarith [(bp m 0)]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have ht := ih (by omega)
      linarith [nearby m j (by omega)]
  simpa [bsame] using h m le_rfl

private theorem sumF (m : ℕ) : (∑ i ∈ range (m+1), (1/F i)^2) ≤ 3 := by
  suffices h : (∑ i ∈ range (m+1), (1/F i)^2) ≤ 3-2/((m:ℝ)+1) by
    linarith [show 0 ≤ 2/((m:ℝ)+1) by positivity]
  induction m with
  | zero => norm_num [F]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have ht : (m:ℝ)+1 ≤ F (m+1) := by
      unfold F
      exact_mod_cast Nat.self_le_factorial (m+1)
    have hpos : 0 < (m:ℝ)+1 := by positivity
    have hpos' : 0 < (m:ℝ)+1+1 := by positivity
    have hh := one_div_le_one_div_of_le hpos ht
    have hh' := pow_le_pow_left₀ (one_div_nonneg.mpr (fp (m+1)).le) hh 2
    have hstep : (1/((m:ℝ)+1))^2 ≤ 2/((m:ℝ)+1)-2/((m:ℝ)+1+1) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    push_cast
    linarith
end
end OMA.S_mo_373858

namespace OMA.S_mo_373858
open Finset
noncomputable section

private theorem coordinates (m i : ℕ) (hi : i ≤ m) :
    (∀ x, (x i)^2 ≤ b m i * energy m x) ∧
    ∃ y, y i=1 ∧ b m i * energy m y=1 := by
  let s := (range (m+1)).erase i
  have his : insert i s = range (m+1) := insert_erase (mem_range.mpr (by omega))
  have he (x : ℕ → ℝ) : Q (insert i s) (fun j => 1/F j*x j) = energy m x := by
    rw [his]
    simp [Q,energy,d,F,div_eq_mul_inv,mul_comm,mul_left_comm]
  obtain ⟨hl,⟨y,hyi,hy⟩⟩ := pin i s (by simp [s]) (fun j => 1/F j)
    (fun j _ => (one_div_pos.mpr (fp j)).ne')
  have hid : b m i * ((1/F i)*(∏ j ∈ s, r i j))^2 = d i i := diagProduct m i hi
  have factor (a : ℝ) : b m i * ((1/F i*a*(∏ j ∈ s,r i j))^2/d i i) = a^2 := by
    rw [mul_div_assoc',div_eq_iff (dp i i).ne']
    rw [←hid]
    ring
  refine ⟨fun x => ?_,⟨y,hyi,?_⟩⟩
  · rw [←he,←factor (x i)]
    exact mul_le_mul_of_nonneg_left (hl x) (bp ..).le
  · rw [←he,hy,←mul_one (1/F i)]
    simpa using factor 1

private theorem highEnergy (m : ℕ) (x : ℕ → ℝ) : energy m x ≤ 3*lengthSq m x := by
  let S := range (m+1)
  let a (i : ℕ) := |x i| * (1/F i)
  have h (i j : ℕ) : ((x i/i.factorial)*(x j/j.factorial))/((i:ℝ)+j+1) ≤ a i*a j := by
    have hu : 1 ≤ (i:ℝ)+j+1 := by linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    have ha : 0 ≤ a i*a j := by
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (one_div_nonneg.mpr (fp i).le))
        (mul_nonneg (abs_nonneg _) (one_div_nonneg.mpr (fp j).le))
    apply (div_le_iff₀ (by linarith)).2
    calc
      _ ≤ |(x i/i.factorial)*(x j/j.factorial)| := le_abs_self _
      _ = a i*a j := by simp [a,F,abs_mul,div_eq_mul_inv]
      _ ≤ _ := le_mul_of_one_le_right ha hu
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, a i*a j :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))
    _ = (∑ i ∈ S,a i)^2 := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ (∑ i ∈ S,|x i|^2)*(∑ i ∈ S,(1/F i)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |x i|) (fun i => 1/F i)
    _ = (∑ i ∈ S,(1/F i)^2)*lengthSq m x := by simp [lengthSq,S,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sumF m) (by unfold lengthSq; positivity)

private theorem lowEnergy (m : ℕ) (x : ℕ → ℝ) : lengthSq m x ≤ 4*scale m * energy m x := by
  have hnon : 0 ≤ energy m x := by
    have h₀ := (coordinates m 0 (Nat.zero_le m)).1 x
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₀) (bp ..)
  calc
    _ ≤ ∑ i ∈ range (m+1), b m i * energy m x :=
      sum_le_sum (fun i hi => (coordinates m i (by have := mem_range.mp hi; omega)).1 x)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sumB m) hnon

private theorem positive (m : ℕ) (x : ℕ → ℝ) (hx : 0 < lengthSq m x) : 0 < energy m x := by
  have hb : 0 < scale m := bsame m ▸ bp m m
  exact pos_of_mul_pos_right (hx.trans_le (lowEnergy m x)) (by positivity : 0 ≤ 4*scale m)
end
end OMA.S_mo_373858

open OMA.S_mo_373858 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_373858.main := by
  intro m
  refine ⟨positive m,?_⟩
  let T : Set ℝ := {r | ∃ x y : ℕ → ℝ, 0 < lengthSq m x ∧ 0 < lengthSq m y ∧
    r = (energy m x * lengthSq m y)/(lengthSq m x * energy m y)}
  change scale m ≤ sSup T ∧ sSup T ≤ _
  have upper : ∀ u ∈ T, u ≤ 12*scale m := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    apply (div_le_iff₀ (mul_pos hx (positive m y hy))).2
    calc
      _ ≤ (3*lengthSq m x)*(4*scale m*energy m y) :=
        mul_le_mul (highEnergy m x) (lowEnergy m y) hy.le (by positivity)
      _ = _ := by ring
  let z (i : ℕ) : ℝ := if i=0 then 1 else 0
  have hnorm : lengthSq m z=1 := by simp [lengthSq,z,ite_pow]
  have henergy : energy m z=1 := by
    simp [energy,z,ite_div,ite_mul,mul_ite,Finset.sum_ite_eq',Nat.factorial_zero]
  obtain ⟨y,hy,hgood⟩ := (coordinates m m le_rfl).2
  rw [bsame] at hgood
  have hylen : 1 ≤ lengthSq m y := by
    have h := Finset.single_le_sum (f := fun i => (y i)^2) (fun i _ => sq_nonneg (y i))
      (show m∈range (m+1) by simp)
    simpa [hy,lengthSq] using h
  have hypos : 0 < lengthSq m y := by linarith
  have epos := positive m y hypos
  have hmem : lengthSq m y / energy m y ∈ T :=
    ⟨z,y,hnorm ▸ zero_lt_one,hypos,by rw [hnorm,henergy,one_mul,one_mul]⟩
  refine ⟨le_trans ((le_div_iff₀ epos).2 (hgood ▸ hylen)) (le_csSup ⟨_,upper⟩ hmem),?_⟩
  exact csSup_le ⟨_,hmem⟩ upper
