import OMAStatements.S_mo_408662

namespace OMA.S_mo_408662
open Matrix Polynomial Finset

private lemma periodic {n : ℕ} {z : ℂ} (hz : z^n=1) (i : ℕ) : z^(i%n)=z^i := by
  nth_rw 2 [← Nat.mod_add_div i n]
  rw [pow_add,pow_mul,hz,one_pow,mul_one]

private lemma unit_norm {n : ℕ} {z : ℂ} (hn : 0<n) (hz : z^n=1) : ‖z‖=1 := by
  have h : ‖z‖^n=1 := by rw [←norm_pow,hz,norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h

private lemma apply_wave {n : ℕ} [NeZero n] (c : ℕ→ℂ) (z : ℂ) (hz : z^n=1) (i : Fin n) :
    (hankel n c *ᵥ (fun j : Fin n => z^j.val)) i = (z^i.val)⁻¹ * transform n c z := by
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hz0 : z≠0 := by intro he; simp [he,hn.ne'] at hz
  have shift (j : Fin n) : z^(i+j).val=z^i.val*z^j.val := by
    rw [Fin.val_add,periodic hz,pow_add]
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hz0)]
  change z^i.val * (∑ j : Fin n, c (i+j).val*z^j.val) = transform n c z
  rw [Finset.mul_sum]
  calc (∑ j : Fin n, z^i.val*(c (i+j).val*z^j.val)) = ∑ j : Fin n, c (i+j).val*z^(i+j).val := by
         apply sum_congr rfl
         intro j _
         rw [shift]; ring
       _ = ∑ j : Fin n, c j.val*z^j.val := Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin n => c j.val*z^j.val)
       _ = _ := Fin.sum_univ_eq_sum_range (fun j => c j*z^j) n

private lemma gram_wave {n : ℕ} [NeZero n] (c : ℕ→ℂ) (z : ℂ) (hz : z^n=1) (i : Fin n) :
    (((hankel n c)ᴴ*hankel n c) *ᵥ (fun j : Fin n => z^j.val)) i =
      (‖transform n c z‖^2 : ℝ) * z^i.val := by
  have hnorm := unit_norm (Nat.pos_of_ne_zero (NeZero.ne n)) hz
  have hinv : star z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  have h1 : hankel n c *ᵥ (fun j : Fin n => z^j.val) = (transform n c z) • (fun j : Fin n => (star z)^j.val) := by
    funext j
    rw [apply_wave c z hz j,Pi.smul_apply,smul_eq_mul,hinv,inv_pow,mul_comm]
  have h2 : (hankel n c)ᴴ = hankel n (fun j => star (c j)) := by
    ext j l; simp [hankel,add_comm]
  have hz' : (star z)^n=1 := by rw [←star_pow,hz,star_one]
  have hc : transform n (fun j => star (c j)) (star z)=star (transform n c z) := by
    simp [transform,star_sum,star_pow,star_mul,mul_comm]
  rw [←mulVec_mulVec,h1,h2,mulVec_smul,Pi.smul_apply,apply_wave _ _ hz',hc,hinv,inv_pow,inv_inv]
  rw [smul_eq_mul,Complex.ofReal_pow,←Complex.mul_conj' (transform n c z)]
  rw [starRingEnd_apply]
  ring

private lemma gram_spectrum (n : ℕ) (hn : 0<n) (c : ℕ→ℂ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) :
    ((hankel n c)ᴴ*hankel n c).charpoly =
      ∏ i : Fin n, (X-C ((‖transform n c (ζ^i.val)‖^2 : ℝ) : ℂ)) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let V := (Matrix.vandermonde (fun i : Fin n => ζ^i.val))ᵀ
  let D := Matrix.diagonal (fun i : Fin n => ((‖transform n c (ζ^i.val)‖^2 : ℝ) : ℂ))
  let G := (hankel n c)ᴴ*hankel n c
  have hv : V.det≠0 := by
    rw [show V.det=(Matrix.vandermonde (fun i : Fin n => ζ^i.val)).det from Matrix.det_transpose _]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h)
  have he : G*V=V*D := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hz : (ζ^j.val)^n=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    simpa [G,V,Matrix.mul_apply, Matrix.mulVec, dotProduct,Matrix.vandermonde_apply, mul_comm] using gram_wave c (ζ^j.val) hz i
  have hU : IsUnit V := V.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hv)
  obtain ⟨u,hu⟩:=hU
  rw [←hu] at he
  have hG : G=(u:Matrix (Fin n) (Fin n) ℂ)*D*(↑(u⁻¹) : Matrix (Fin n) (Fin n) ℂ) := by rw [←he,mul_assoc]; simp
  change G.charpoly=_
  rw [hG,Matrix.charpoly_mul_comm,←mul_assoc]
  simp [D, Matrix.charpoly_diagonal]

end OMA.S_mo_408662

namespace OMA.S_mo_408662
open Matrix Polynomial Finset

private lemma split_transform (n : ℕ) (c : ℕ→ℂ) (z : ℂ) :
    transform (2*n) c z=transform n (fun i => c (2*i)) (z^2)+z*transform n (fun i => c (2*i+1)) (z^2) := by
  unfold transform
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 from rfl,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ,←pow_mul,pow_add,pow_one]
    ring

private lemma alias_pair (n : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    let E := transform n (fun i => c (2*i)) (z^2)
    let B := transform n (fun i => c (2*i+1)) (z^2)
    transform (2*n) c z = E+z*B ∧ transform (2*n) c (-z) = E-z*B ∧
      (‖z‖=1 →
        |‖transform (2*n) c z‖-‖transform (2*n) c (-z)‖| ≤ 2*‖B‖ ∧
        2*‖B‖ ≤ ‖transform (2*n) c z‖+‖transform (2*n) c (-z)‖) := by
  intro E B
  have e := split_transform n c z
  have o := split_transform n c (-z)
  change transform (2*n) c z=E+z*B at e
  rw [neg_sq] at o
  change transform (2*n) c (-z)=E+ -z*B at o
  rw [neg_mul,←sub_eq_add_neg] at o
  refine ⟨e,o,fun hz => ?_⟩
  rw [e,o]
  have split : E+z*B-(E-z*B)=2*z*B := by ring
  have mag : ‖E+z*B-(E-z*B)‖=2*‖B‖ := by rw [split,norm_mul,norm_mul,hz]; norm_num
  rw [←mag]
  exact ⟨abs_norm_sub_norm_le _ _,norm_sub_le _ _⟩

private lemma realize_samples (N : ℕ) (d : ℕ→ℝ) : ∃ P : ℝ[X], ∀ i<N, P.eval ((i:ℝ)+1)=d i := by
  let v (i:ℕ) : ℝ := i+1
  have inj : Set.InjOn v (range N) := by
    intro i _ j _ he
    change (i:ℝ)+1=(j:ℝ)+1 at he
    exact_mod_cast add_right_cancel he
  exact ⟨Lagrange.interpolate (range N) v d, fun _ hi => Lagrange.eval_interpolate_at_node d inj (mem_range.mpr hi)⟩

private lemma no_upper (n : ℕ) (hn : 0<n) (b : ℕ→ℝ) (R : ℝ) : ∃ P : ℝ[X],
    (∀ i<n, P.eval (2*((i:ℝ)+1))=b i) ∧
    ∀ z : ℂ, z^(2*n)=1 → R ≤ ‖transform (2*n) (fun i => ((P.eval ((i:ℝ)+1) : ℝ) : ℂ)) z‖ := by
  let S := ∑ i ∈ range n, |b i|
  let K := |R|+S
  let u (i:ℕ) : ℝ := if i=0 then K else if i%2=1 then b (i/2) else 0
  obtain ⟨P,eval⟩:=realize_samples (2*n) u
  have old (i : ℕ) (hi : i<n) : P.eval (2*((i:ℝ)+1))=b i := by
    have h := eval (2*i+1) (by omega)
    rw [show ((2*i+1:ℕ):ℝ)+1=2*((i:ℝ)+1) by push_cast; ring] at h
    simpa [u,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega] using h
  refine ⟨P,old,?_⟩
  intro z hz
  have hnorm : ‖z‖=1 := unit_norm (by omega : 0<2*n) hz
  let c (i : ℕ) : ℂ := (P.eval ((i:ℝ)+1) : ℝ)
  have evenPart : transform n (fun i => c (2*i)) (z^2)=(K:ℂ) := by
    unfold transform
    rw [sum_eq_single 0]
    · have h0 : P.eval 1=K := by simpa [u] using eval 0 (by omega)
      simp [c,h0]
    · intro i hi hne
      dsimp only [c]
      rw [eval (2*i) (by have := mem_range.mp hi; omega)]
      simp [u,hne]
    · simp [hn]
  have oddPart : ‖transform n (fun i => c (2*i+1)) (z^2)‖≤S := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun i hi => ?_))
    have ho := old i (mem_range.mp hi)
    have he : c (2*i+1)=(b i:ℂ) := by
      dsimp only [c]
      push_cast
      rw [show 2*(i:ℝ)+1+1=2*((i:ℝ)+1) by ring,ho]
    simp [he,hnorm]
  change R≤‖transform (2*n) c z‖
  rw [split_transform,evenPart]
  let B:=transform n (fun i => c (2*i+1)) (z^2)
  have e := norm_sub_le ((K:ℂ)+z*B) (z*B)
  rw [add_sub_cancel_right,norm_mul,hnorm,one_mul] at e
  have hK : 0≤K := add_nonneg (abs_nonneg _) (sum_nonneg (fun _ _ => abs_nonneg _))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hK] at e
  change R≤‖(K:ℂ)+z*B‖
  change ‖B‖≤S at oddPart
  dsimp only [K] at e
  linarith [le_abs_self R]

end OMA.S_mo_408662

theorem OMA.solution : type_of% @OMA.S_mo_408662.main :=
  ⟨OMA.S_mo_408662.gram_spectrum, OMA.S_mo_408662.alias_pair, OMA.S_mo_408662.realize_samples, OMA.S_mo_408662.no_upper⟩
