import OMAStatements.S_mo_159844

namespace OMA.S_mo_159844
open Finset Matrix
noncomputable section

private def form {ι : Type*} [Fintype ι] (A : Mat ι) (x : ι → ℝ) := ∑ i, x i*A.mulVec x i
private def pd {ι : Type*} [Fintype ι] (A : Mat ι) := ∀ x ≠ 0, 0 < form A x
private theorem weight {ι : Type*} [Fintype ι] (E : Mat ι) (hs : sym E) (δ : ℝ) (hr : rows E δ)
    (x : ι → ℝ) : -(δ*∑ i,(x i)^2) ≤ form E x := by
  let a (i j : ι) := |E i j| * (x i)^2
  have oneTerm (i j : ι) : -(a i j+a j i) ≤ 2*(x i*(E i j*x j)) := by
    have h := mul_nonneg (abs_nonneg (E i j)) (sq_nonneg (|x i|-|x j|))
    have h' : -( |x i| * |E i j| * |x j| ) ≤ x i*E i j*x j := by
      simpa [abs_mul] using neg_abs_le (x i*E i j*x j)
    dsimp [a]
    rw [hs j i]
    nlinarith only [h,h',sq_abs (x i),sq_abs (x j),
      congrArg (fun z => |E i j| * z) (sq_abs (x i)),congrArg (fun z => |E i j| * z) (sq_abs (x j))]
  have hl := Finset.sum_le_sum (s := univ) (fun (i : ι) _ => Finset.sum_le_sum (s := univ)
    (fun (j : ι) _ => oneTerm i j))
  have swap : (∑ i,∑ j,a j i) = ∑ i,∑ j,a i j := Finset.sum_comm
  have hup : (∑ i,∑ j,a i j) ≤ δ*∑ i,(x i)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    simp only [a,←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  simp only [sum_neg_distrib,Finset.sum_add_distrib,←Finset.mul_sum,swap] at hl
  change _ ≤ ∑ i,x i*∑ j, E i j*x j
  linarith

private theorem formAdd {ι : Type*} [Fintype ι] (A B : Mat ι) (x : ι → ℝ) :
    form (A+B) x = form A x+form B x := by simp [form,Matrix.add_mulVec,mul_add,sum_add_distrib]

private theorem posAdd {ι : Type*} [Fintype ι] (A E : Mat ι) (μ δ : ℝ) (hc : coercive A μ)
    (hs : sym E) (hr : rows E δ) (hd : δ < μ) : pd (A+E) := by
  intro x hx
  have hex : ∃ i, x i≠0 := by
    by_contra! hh
    exact hx (funext hh)
  obtain ⟨i,hi⟩ := hex
  have hn : 0 < ∑ j,(x j)^2 :=
    (sq_pos_of_ne_zero hi).trans_le (single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i))
  rw [formAdd]
  have h := hc x
  change μ*_ ≤ form A x at h
  linarith [weight E hs δ hr x,mul_pos (sub_pos.mpr hd) hn]

private theorem bij {ι : Type*} [Fintype ι] (H : Mat ι) (h : pd H) : Function.Bijective H.mulVec := by
  have inj : Function.Injective H.mulVecLin := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.2
    intro x hx
    by_contra hn
    have hp := h x hn
    change H.mulVec x=0 at hx
    simp [form,hx] at hp
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

private theorem symAdd {ι : Type*} {A B : Mat ι} (hA : sym A) (hB : sym B) : sym (A+B) :=
  fun i j => by simp only [Matrix.add_apply,hA i j,hB i j]

private theorem idCoerc {ι : Type*} [Fintype ι] [DecidableEq ι] : coercive (1 : Mat ι) 1 := by
  intro x
  simp [pow_two]

end
end OMA.S_mo_159844

namespace OMA.S_mo_159844
open Finset Matrix
noncomputable section
private def pad {ι : Type*} (u : ι → ℝ) : Option ι → ℝ := fun i => i.elim 0 u
private def block {ι : Type*} (e : ι → ℝ) (F : Mat ι) : Mat (Option ι)
  | none,none => 0
  | some i,none => e i
  | none,some i => e i
  | some i,some j => F i j

private theorem padNone {ι : Type*} [Fintype ι] (H : Mat (Option ι)) (u : ι → ℝ) :
    H.mulVec (pad u) none = ∑ j, H none (some j)*u j := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,pad]
private theorem padSome {ι : Type*} [Fintype ι] (H : Mat (Option ι)) (u : ι → ℝ) (i : ι) :
    H.mulVec (pad u) (some i) = (principal H).mulVec u i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,pad,principal]
private theorem pdPrincipal {ι : Type*} [Fintype ι] (H : Mat (Option ι)) (hp : pd H) :
    pd (principal H) := by
  intro x hx
  have hn : pad x ≠ 0 := by
    intro he
    exact hx (funext (fun i => congrFun he (some i)))
  simpa [form,Fintype.sum_option,padSome,pad] using hp (pad x) hn

private theorem signRule {ι : Type*} [Fintype ι] (H : Mat (Option ι)) (hp : pd H)
    (x : Option ι → ℝ) (u : ι → ℝ) (hx : H.mulVec x=1) (hu : (principal H).mulVec u=1) :
    0 < x none ↔ ∑ j,H none (some j)*u j < 1 := by
  let v := x-pad u
  let b := ∑ j,H none (some j)*u j
  have hn : H.mulVec v none = 1-b := by
    simp [v,Matrix.mulVec_sub,hx,padNone,b]
  have hs (j : ι) : H.mulVec v (some j) = 0 := by
    simp [v,Matrix.mulVec_sub,hx,padSome,hu]
  have he : form H v = x none*(1-b) := by
    simp only [form,Fintype.sum_option,hn,hs,mul_zero,sum_const_zero,add_zero]
    simp [v,pad]
  by_cases hv : v=0
  · have h₁ : x none=0 := by simpa [v,pad] using congrFun hv none
    have h₂ : 0=1-b := by simpa [hv] using hn
    change 0 < x none ↔ b<1
    constructor <;> intro h <;> linarith
  · have hh := hp v hv
    rw [he,mul_pos_iff] at hh
    change 0 < x none ↔ b<1
    rcases hh with hh|hh <;> constructor <;> intro h <;> linarith [hh.1,hh.2]

private theorem blockTest {ι : Type*} [Fintype ι] (A : Mat (Option ι)) (μ r : ℝ)
    (_hA : sym A) (hc : coercive A μ) (hr : r ≤ μ) : protectedAt A none r ↔ test A r := by
  constructor
  · intro h δ hδ hδr F e hs he hFe u hu
    let E := block e F
    have es : sym E := by rintro (_|i) (_|j) <;> first | rfl | apply hs
    have er : rows E δ := by
      rintro (_|i)
      · simpa [E,block,Fintype.sum_option] using he
      · simpa [E,block,Fintype.sum_option] using hFe i
    obtain ⟨hb,hx⟩ := h δ hδ hδr E es er
    obtain ⟨x,h⟩ := hb.2 1
    have hp := posAdd A E μ δ hc es er (hδr.trans_le hr)
    exact (signRule (A+E) hp x u h hu).1 (hx x h)
  · intro h δ hδ hδr E hes her
    have hp := posAdd A E μ δ hc hes her (hδr.trans_le hr)
    refine ⟨bij _ hp,?_⟩
    intro x hx
    obtain ⟨u,hu⟩ := (bij _ (pdPrincipal _ hp)).2 1
    apply (signRule _ hp x u hx hu).2
    have he := her none
    rw [Fintype.sum_option] at he
    have he' : (∑ j, |E none (some j)|) ≤ δ := by linarith [abs_nonneg (E none none)]
    have hr' (j : ι) : |E none (some j)| + ∑ k,|principal E j k| ≤ δ := by
      simpa only [Fintype.sum_option,hes (some j) none,principal] using her (some j)
    exact h δ hδ hδr (principal E) (fun j => E none (some j)) (fun i j => hes _ _) he' hr' u hu
end
end OMA.S_mo_159844

namespace OMA.S_mo_159844
open Finset Matrix
noncomputable section
private theorem infNorm {ι : Type*} [Fintype ι] (H : Mat ι) (K : ℝ) (hK : 0 ≤ K)
    (hr : rows H K) (x : ι → ℝ) : ‖H.mulVec x‖ ≤ K*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg x))).2
  intro i
  calc
    _ ≤ ∑ j, ‖H i j*x j‖ := norm_sum_le .. 
    _ ≤ ∑ j, |H i j| * ‖x‖ := sum_le_sum (fun j _ => by
      rw [norm_mul,Real.norm_eq_abs (H i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _))
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hr i) (norm_nonneg _)

private theorem general {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Mat ι) (K : ℝ) (hK : 0<K)
    (hinv : B*A=1) (hA : A.mulVec 1=1) (hB : rows B K) (i : ι) :
    protectedAt A i (1/(2*K)) := by
  intro δ hd hδ E _ hE
  have hhalf : K*δ < 1/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*K)).mp hδ
    linarith
  have hbound (v : ι → ℝ) : ‖B.mulVec (E.mulVec v)‖ ≤ (K*δ)*‖v‖ :=
    (infNorm B K hK.le hB _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (infNorm E δ hd hE v) hK.le)
  have id (v : ι → ℝ) : B.mulVec ((A+E).mulVec v)=v+B.mulVec (E.mulVec v) := by
    rw [Matrix.add_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec]
  have inj : Function.Injective (A+E).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.2
    intro v hv
    change (A+E).mulVec v=0 at hv
    have hh := id v
    rw [hv,Matrix.mulVec_zero] at hh
    have hv' : B.mulVec (E.mulVec v) = -v := eq_neg_of_add_eq_zero_right hh.symm
    have hb := hbound v
    rw [hv',norm_neg] at hb
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    nlinarith
  refine ⟨⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,?_⟩
  intro x hx
  have hB1 : B.mulVec 1=1 := by
    rw [←hA,Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec,hA]
  have hsol := id x
  rw [hx,hB1] at hsol
  let y := B.mulVec (E.mulVec x)
  have hxnorm : ‖x‖ ≤ 1+‖y‖ := by
    have he : x=1-y := eq_sub_iff_add_eq.mpr hsol.symm
    rw [he]
    have h1 : ‖(1 : ι → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
    exact (norm_sub_le (1 : ι → ℝ) y).trans (add_le_add_left h1 _)
  have hy : ‖y‖ < 1 := by
    have hh := hbound x
    change ‖y‖ ≤ _ at hh
    have hprod := mul_le_mul_of_nonneg_left hxnorm (mul_nonneg hK.le hd)
    nlinarith [mul_lt_mul_of_pos_right hhalf (by positivity : 0<1+‖y‖)]
  have hcoord := congrFun hsol i
  change 1=x i+y i at hcoord
  have hab : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
  linarith [le_abs_self (y i)]
end
end OMA.S_mo_159844

namespace OMA.S_mo_159844
open Finset Matrix
noncomputable section
private theorem comp {ι : Type*} [Fintype ι] [Nonempty ι] (B : Mat ι) (hB : ∀ i j, 0 ≤ B i j)
    {δ : ℝ} (hd : δ < 1) (hr : rows B δ) (w : ι → ℝ)
    (hw : ∀ j, w j ≤ B.mulVec w j) : ∀ j,w j ≤ 0 := by
  classical
  obtain ⟨j,_,hj⟩ := univ.exists_max_image w univ_nonempty
  suffices hm : w j ≤ 0 from fun i => (hj i (mem_univ i)).trans hm
  by_contra! hp
  have h₁ : B.mulVec w j ≤ (∑ k,B j k)*w j := by
    rw [sum_mul]
    exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hj k (mem_univ k)) (hB j k))
  have h₂ : (∑ k,B j k) ≤ δ := by simpa [abs_of_nonneg (hB j _)] using hr j
  linarith [hw j,mul_lt_mul_of_pos_right (h₂.trans_lt hd) hp]

private theorem energyInv {ι : Type*} [Fintype ι] (L : Mat ι) (hL : sym L) (hpd : pd L)
    (z g : ι → ℝ) (hz : L.mulVec z=1) (hg : L.mulVec 1=g) (hgp : 0 < ∑ j,g j) :
    (∑ j,g j*z j) = Fintype.card ι ∧ (Fintype.card ι : ℝ)^2 ≤ (∑ j,g j)*(∑ j,z j) := by
  have sw (u v : ι → ℝ) : (∑ j, L.mulVec u j*v j) = ∑ j,u j*L.mulVec v j := by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hL j i]
    ring
  have hzsum := sw 1 z
  rw [hz,hg] at hzsum
  simp only [Pi.one_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hzsum
  refine ⟨hzsum,?_⟩
  let N : ℝ := Fintype.card ι
  let G := ∑ j,g j
  let t := N/G
  let w := z-t • (1 : ι → ℝ)
  have he : form L w = (∑ j,z j) -2*t*N+t^2*G := by
    have hw : L.mulVec w = 1-t • g := by simp [w,Matrix.mulVec_sub,Matrix.mulVec_smul,hz,hg]
    simp only [form,hw,w,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
      sub_mul,mul_sub,Finset.sum_sub_distrib]
    have hsum : (∑ j,z j*(t*g j)) = t*N := by
      change _ = t*(Fintype.card ι:ℝ)
      rw [←hzsum]
      simp only [Finset.mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    simp only [hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp only [N,G]
    simp only [←Finset.mul_sum]
    ring
  have hpos : 0 ≤ form L w := by
    by_cases h : w=0
    · simp [h,form]
    · exact (hpd _ h).le
  rw [he] at hpos
  change N^2 ≤ G*_
  change 0<G at hgp
  dsimp only [t] at hpos
  field_simp at hpos
  nlinarith

end
end OMA.S_mo_159844

namespace OMA.S_mo_159844
open Finset Matrix
noncomputable section
private theorem onePrincipal {ι : Type*} [DecidableEq ι] : principal (1 : Mat (Option ι)) = 1 := by
  ext i j
  simp [principal,Matrix.one_apply]
private theorem idSym {ι : Type*} [DecidableEq ι] : sym (1 : Mat ι) := by
  intro i j
  simp [Matrix.one_apply,eq_comm]

private theorem idLower (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : r ≤ radius n) :
    protectedAt (1 : Mat (Option (Fin n))) none r := by
  let : NeZero n := ⟨by omega⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hdpos : 0 < 2*(n:ℝ)-1 := by linarith
  have hR : radius n ≤ 1 := (div_le_iff₀ hdpos).2 (by linarith)
  apply (blockTest _ 1 r idSym idCoerc (hr.trans hR)).2
  intro δ hd hδ F e hF he hb u hu
  have hδ' : δ<1 := (hδ.trans_le hr).trans_le hR
  have hsmall := (lt_div_iff₀ hdpos).1 (hδ.trans_le hr)
  let a (i : Fin n) := |e i|
  let gap (i : Fin n) := δ-a i-∑ j,|F i j|
  have gh (i : Fin n) : 0 ≤ gap i := by dsimp [gap,a]; linarith [hb i]
  let B : Mat (Fin n) := fun i j => |F i j| + if i=j then gap i else 0
  have ble (i j : Fin n) : |F i j| ≤ B i j := by
    dsimp [B]
    split_ifs <;> linarith [gh i]
  have bn (i j : Fin n) : 0 ≤ B i j := (abs_nonneg _).trans (ble i j)
  have bs : sym B := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp [B,h,Ne.symm h,hF i j]
  have br (i : Fin n) : (∑ j,B i j)=δ-a i := by simp [B,Finset.sum_add_distrib,gap]
  have brow : rows B δ := by
    intro i
    simp [abs_of_nonneg (bn i _),br,a]
  have br' : rows (-B) δ := by simpa [rows] using brow
  have bs' : sym (-B) := fun i j => congrArg Neg.neg (bs i j)
  let L : Mat (Fin n) := 1 + -B
  have lpd : pd L := posAdd _ _ 1 δ idCoerc bs' br' hδ'
  obtain ⟨z,hz⟩ := (bij L lpd).2 1
  have hz' (j : Fin n) : z j-B.mulVec z j=1 := by
    simpa [L,Matrix.add_mulVec,Matrix.neg_mulVec,sub_eq_add_neg] using congrFun hz j
  let g (i : Fin n) := 1-δ+a i
  have hg : L.mulVec 1=g := by
    funext i
    change ((1+ -B : Mat (Fin n)).mulVec 1) i = _
    rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec]
    simp [Matrix.mulVec,dotProduct,br,g]
    ring
  have gpos : 0 < ∑ i,g i := Finset.sum_pos
    (fun i _ => add_pos_of_pos_of_nonneg (sub_pos.mpr hδ') (abs_nonneg _)) univ_nonempty
  obtain ⟨hgz,hsq⟩ := energyInv L (symAdd idSym bs') lpd z g hz hg gpos
  let v (i : Fin n) := |u i|
  have hsub (j : Fin n) : v j ≤ 1+B.mulVec v j := by
    rw [onePrincipal,Matrix.add_mulVec,Matrix.one_mulVec] at hu
    have hv := congrFun hu j
    change u j+F.mulVec u j=1 at hv
    have ht : u j = 1-F.mulVec u j := by linarith
    calc
      _ = |1-F.mulVec u j| := congrArg abs ht
      _ ≤ 1+|F.mulVec u j| := by simpa using abs_sub (1:ℝ) (F.mulVec u j)
      _ ≤ _ := by
        apply add_le_add_right
        calc
          _ ≤ ∑ k,|F j k*u k| := Finset.abs_sum_le_sum_abs ..
          _ ≤ _ := Finset.sum_le_sum (fun k _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ble j k) (abs_nonneg _))
  have hc := comp B bn hδ' brow (v-z) (fun j => by
    rw [Matrix.mulVec_sub]
    change v j-z j ≤ B.mulVec v j-B.mulVec z j
    linarith [hsub j,hz' j])
  have hcomp (j : Fin n) : v j ≤ z j := sub_nonpos.mp (hc j)
  have hbound : (∑ j,e j*u j) ≤ ∑ j,a j*z j := by
    apply sum_le_sum
    intro j _
    exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (hcomp j) (abs_nonneg _)))
  have hoff (j : Fin n) : (1 : Mat (Option (Fin n))) none (some j)=0 := Matrix.one_apply_ne (by simp)
  simp only [hoff,zero_add]
  by_contra! hf
  have hgz' : (1-δ)*(∑ j,z j)+(∑ j,a j*z j) = n := by
    simpa [g,add_mul,Finset.sum_add_distrib,←Finset.mul_sum] using hgz
  have ht : (∑ j,g j) ≤ n*(1-δ)+δ := by
    simp only [g,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact add_le_add_right he _
  have znon : 0 ≤ ∑ j,z j := sum_nonneg (fun j _ => (abs_nonneg _).trans (hcomp j))
  simp only [Fintype.card_fin] at hsq
  have h₁ := hsq.trans (mul_le_mul_of_nonneg_right ht znon)
  have h₂ : (1-δ)*(∑ j,z j) ≤ n-1 := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hδ').le) hd)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr hδ').le
  nlinarith only [h₃,h₄,hsmall]
end
end OMA.S_mo_159844

namespace OMA.S_mo_159844
open Finset Matrix
noncomputable section

private theorem allSites (n : ℕ) (r : ℝ)
    (h : protectedAt (1 : Mat (Option (Fin n))) none r) (i : Option (Fin n)) : protectedAt 1 i r := by
  classical
  intro δ hd hδ E hs hr
  refine ⟨(h δ hd hδ E hs hr).1,?_⟩
  intro x hx
  let e := Equiv.swap none i
  let F : Mat (Option (Fin n)) := fun j k => E (e j) (e k)
  have fs : sym F := fun j k => hs _ _
  have fr : rows F δ := fun j => (Equiv.sum_comp e (fun k => |E (e j) k|)).le.trans (hr _)
  have hy : (1+F).mulVec (x ∘ e)=1 := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at hx ⊢
    funext j
    have hi := congrFun hx (e j)
    change x (e j)+(∑ k,E (e j) k*x k)=1 at hi
    change x (e j)+(∑ k,E (e j) (e k)*x (e k))=1
    rw [Equiv.sum_comp e (fun k => E (e j) k*x k)]
    exact hi
  simpa [e] using (h δ hd hδ F fs fr).2 _ hy

private theorem idUpper (n : ℕ) (hn : 1 ≤ n) (r : ℝ)
    (h : protectedAt (1 : Mat (Option (Fin n))) none r) : r ≤ radius n := by
  by_contra! hr
  let N : ℝ := n
  have hN : 1 ≤ N := by change (1:ℝ) ≤ n; exact_mod_cast hn
  let d : ℝ := 1/(2*N-1)
  have hD : 0 < 2*N-1 := by linarith
  have hdp : 0 < d := one_div_pos.mpr hD
  have hnp : 0<N := by linarith
  have hd : radius n=N*d := by simp [radius,d,N,div_eq_mul_inv]
  let F : Mat (Fin n) := diagonal (fun _ => -((N-1)*d))
  let E := block (fun _ : Fin n => d) F
  have hgap : 0 ≤ (N-1)*d := mul_nonneg (sub_nonneg.mpr hN) hdp.le
  have es : sym E := by
    rintro (_|i) (_|j) <;> try rfl
    simp [E,block,F,diagonal_apply,eq_comm]
  have er : rows E (radius n) := by
    rintro (_|i)
    · simp [E,block,Fintype.sum_option,abs_of_pos hdp,hd,N]
    · simp [E,block,F,Fintype.sum_option,diagonal_apply,abs_of_pos hdp,
        apply_ite abs,abs_of_nonneg hgap,hd]
      ring_nf
      linarith
  let y := pad (fun _ : Fin n => (2*N-1)/N)
  have hy : (1+E).mulVec y=1 := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec]
    funext j
    cases j with
    | none =>
      simp only [Pi.add_apply,y,padNone,E,block,pad,Option.elim_none,zero_add,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Pi.one_apply]
      change N*(d*((2*N-1)/N))=1
      dsimp only [d]
      field_simp [hD.ne',hnp.ne']
      exact div_self (by linarith)
    | some i =>
      have hp : principal E = F := rfl
      simp only [Pi.add_apply,y,padSome,hp,F,Matrix.mulVec_diagonal,Pi.one_apply]
      change (2*N-1)/N + -((N-1)*d)*((2*N-1)/N)=1
      dsimp only [d]
      field_simp [hD.ne',hnp.ne']
      ring
  have hcontr := (h (radius n) (hd ▸ (mul_pos hnp hdp).le) hr E es er).2 y hy
  exact (lt_irrefl (0 : ℝ)) hcontr

private theorem limitRadius (c : ℝ) (hc : 1/2<c) : ∃ n : ℕ, 1 ≤ n ∧ radius n<c := by
  have hp : 0<2*c-1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(2*c-1))
  refine ⟨k+1,by omega,?_⟩
  have hh := (div_lt_iff₀ hp).1 hk
  apply (div_lt_iff₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k] :
    0<2*((k+1:ℕ):ℝ)-1)).2
  push_cast
  nlinarith
end
end OMA.S_mo_159844

open OMA.S_mo_159844 in
theorem OMA.solution : type_of% @OMA.S_mo_159844.main := by
  refine ⟨fun A μ r => blockTest A μ r,fun A B K => general A B K,?_,limitRadius⟩
  intro n hn r
  exact ⟨fun h => idUpper n hn r (h none),fun hr => allSites n r (idLower n hn r hr)⟩
