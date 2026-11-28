import OMAStatements.S_mo_434958

namespace OMA.S_mo_434958
open Finset

private lemma avg_add {d : ℕ} (f g : Cube d → ℝ) :
    avg (fun x => f x+g x) = avg f +avg g := by simp [avg,Finset.expect_eq_sum_div_card,sum_add_distrib,add_div]
private lemma avg_scale {d : ℕ} (c : ℝ) (f : Cube d → ℝ) : avg (fun x => c*f x)=c*avg f := by
  simp [avg,Finset.expect_eq_sum_div_card, ← mul_sum, mul_div_assoc]
private lemma avg_const {d : ℕ} (c : ℝ) : avg (d:=d) (fun _ => c)=c := Fintype.expect_const c
private lemma avg_mono {d : ℕ} {f g : Cube d → ℝ} (h : ∀ x, f x≤g x) : avg f ≤ avg g :=
  Finset.expect_le_expect fun x _ => h x
private lemma avg_nonneg {d : ℕ} {f : Cube d → ℝ} (h : ∀ x, 0≤f x) : 0≤avg f :=
  Finset.expect_nonneg fun x _ => h x
private lemma avg_cs {d : ℕ} (f g : Cube d → ℝ) :
    avg (fun x => f x*g x)^2 ≤ avg (fun x => f x^2) * avg (fun x => g x^2) :=
  Finset.expect_mul_sq_le_sq_mul_sq _ _ _

private lemma avg_split {d : ℕ} (f : Cube (d+1) → ℝ) :
    avg f = avg (fun x : Cube d => (f (Fin.cons false x) + f (Fin.cons true x))/2) := by
  have he : ∑ x, f x = ∑ y : Bool × Cube d, f (Fin.cons y.1 y.2) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).symm _ _ (fun x => congrArg f (Fin.cons_self_tail x).symm)
  simp [avg, expect_eq_sum_div_card, he, Fintype.sum_prod_type, Fintype.card_pi,
    ← Finset.sum_div, Finset.sum_add_distrib, pow_succ, Cube]
  ring

private lemma moments : ∀ {d : ℕ} (u : Fin d → ℝ),
    avg (fun x => S u x ^ 2) = dot u u ∧ avg (fun x => S u x ^ 4) ≤ 3*(dot u u)^2
  | 0, u => by simp [S,dot,avg,Finset.expect_eq_sum_div_card]
  | d+1,u => by
    let a := u 0
    let w (i : Fin d) := u i.succ
    obtain ⟨h2,h4⟩ := moments w
    have hx (x : Cube d) (b : Bool) : S u (Fin.cons b x) = a*sign b+S w x := by
      simp [S,Fin.sum_univ_succ,a,w]
    have hs : dot u u = a^2+dot w w := by simp [dot, Fin.sum_univ_succ, sq,a,w]
    constructor
    · rw [avg_split,hs]
      calc
        _ = avg (fun x : Cube d => a^2 + S w x ^2) := by
          congr 1; funext x; rw [hx,hx]; simp [sign]; ring
        _ = _ := by rw [avg_add, avg_const,h2]
    · rw [avg_split,hs]
      calc
        _ = avg (fun x : Cube d => (a^4 + (6*a^2)*(S w x)^2) + S w x ^4) := by
          congr 1; funext x; rw [hx,hx]; simp [sign]; ring
        _ = a^4 + (6*a^2) * dot w w + avg (fun x => S w x^4) := by
          rw [avg_add,avg_add,avg_const,avg_scale,h2]
        _ ≤ _ := by nlinarith [sq_nonneg (a^2)]

private def flip {d : ℕ} : Cube d ≃ Cube d where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private lemma flip_S {d : ℕ} (u : Fin d → ℝ) (x : Cube d) : S u (flip x) = - S u x := by
  simp only [S,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  cases hx : x j <;> simp [flip,sign,hx]

end OMA.S_mo_434958
namespace OMA.S_mo_434958
open Finset
private lemma event_sq {d : ℕ} (u : Fin d → ℝ) (t : ℝ) (x : Cube d) :
    event u t x ^2 = event u t x := by unfold event; split <;> norm_num
private lemma event_nn {d : ℕ} (u : Fin d → ℝ) (t : ℝ) (x : Cube d) :
    0 ≤ event u t x := by unfold event; split <;> norm_num

private lemma lower_prob {d : ℕ} (u : Fin d → ℝ) (hu : dot u u=1)
    (t : ℝ) (ht : 0≤t) (ht1 : t<1) : (1-t^2)^2/6 ≤ probability u t := by
  let D (x : Cube d) : ℝ := if t ≤ |S u x| then 1 else 0
  have hflip : avg (fun x => event u t (flip x)) = probability u t :=
    Fintype.expect_equiv flip _ _ fun _ => rfl
  have hD : avg D ≤ 2*probability u t := by
    calc
      _ ≤ avg (fun x => event u t x + event u t (flip x)) := by
        apply avg_mono
        intro x
        dsimp [D,event]
        rw [flip_S]
        split_ifs <;> simp_all [le_abs, le_neg]
      _ = _ := by rw [avg_add,hflip]; unfold probability; ring
  let Z (x : Cube d) := S u x ^2*D x
  have hZ : 1 ≤ t^2+avg Z := by
    calc
      1 = avg (fun x => S u x ^2) := ((moments u).1.trans hu).symm
      _ ≤ avg (fun x => t^2+ Z x) := by
        apply avg_mono
        intro x
        dsimp [Z,D]
        split_ifs with hx
        · nlinarith [sq_nonneg t]
        · rw [mul_zero,add_zero,← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt (lt_of_not_ge hx)) _
      _ = _ := by rw [avg_add,avg_const]
  have hDnon : 0 ≤ avg D := avg_nonneg fun x => by dsimp [D]; split <;> norm_num
  have hds (x : Cube d) : (D x)^2=D x := by dsimp [D]; split <;> norm_num
  have hCS := avg_cs (fun x => S u x ^2) D
  simp only [hds, ← pow_mul] at hCS
  have h4 : avg (fun x => S u x ^4) ≤ 3 := by simpa [hu] using (moments u).2
  have hD0 : 0 ≤ 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)]
  have hp : (1-t^2)^2 ≤ 6*probability u t := calc
    _ ≤ (avg Z)^2 := pow_le_pow_left₀ hD0 (by linarith) _
    _ ≤ _ := (hCS.trans (mul_le_mul_of_nonneg_right h4 hDnon)).trans (by linarith)
  linarith

private lemma general {d : ℕ} (u v : Fin d → ℝ) (c t : ℝ) (hu : dot u u=1) (hv : dot v v=1)
    (hc : 0≤c) (hcu : c ≤ dot u v) (ht : 0≤t) (ht1 : t<1) :
    (1-t^2)^2/6 ≤ probability u t ∧
    c*t-Real.sqrt (6*(1-c^2))/(1-t^2) ≤ conditional u v t := by
  let a := dot u v
  let w (j : Fin d) := v j-a*u j
  let D := 1-t^2
  let p := probability u t
  let K := Real.sqrt (6*(1-c^2))
  let Nu := avg (fun x => S u x *event u t x)
  let Nw := avg (fun x => S w x *event u t x)
  have hprob := lower_prob u hu t ht ht1
  have hD : 0 < D := by dsimp [D]; nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)]
  have hp : 0 < p := lt_of_lt_of_le (show 0 < D^2/6 by positivity) hprob
  have ha : 0 ≤ a := hc.trans hcu
  have hsum : dot w w = 1-a^2 := by
    change ∑ j, (v j-a*u j)*(v j-a*u j) = _
    calc
      _ = ∑ j, (((v j*v j)-(2*a)*(u j*v j)) + a^2*(u j*u j)) :=
        sum_congr rfl fun j _ => by ring
      _ = dot v v-(2*a)*dot u v + a^2*dot u u := by
        simp only [dot,sum_add_distrib,sum_sub_distrib,← mul_sum]
      _ = _ := by rw [hu,hv]; change 1-2*a*a+a^2*1=1-a^2; ring
  have hres : 0 ≤ 1-a^2 := by rw [← hsum]; exact sum_nonneg fun j _ => mul_self_nonneg _
  have hc2 : c^2≤a^2 := pow_le_pow_left₀ hc hcu _
  have hK : K^2=6*(1-c^2) := Real.sq_sqrt (by nlinarith)
  have hcauchy : Nw^2 ≤ (1-a^2)*p := by
    simpa only [Nw,p,probability, event_sq,(moments w).1,hsum] using avg_cs (S w) (event u t)
  have hDsq : D^2≤6*p := by linarith
  have hn : -(K/D)*p ≤ Nw := by
    have hsq : (-D*Nw)^2 ≤ (K*p)^2 := calc
      _ = Nw^2 * D^2 := by ring
      _ ≤ ((1-a^2)*p) * (6*p) := mul_le_mul hcauchy hDsq (sq_nonneg _) (mul_nonneg hres hp.le)
      _ ≤ (6*(1-c^2))*p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg p)]
      _ = _ := by rw [mul_pow,hK]
    have hn := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hp.le)
    apply le_of_mul_le_mul_left (a:=D) _ hD
    calc
      _ = -(K*p) := by field_simp
      _ ≤ _ := by linarith
  have hnu : t*p ≤ Nu := by
    change t*avg (event u t) ≤ _
    rw [← avg_scale]
    apply avg_mono
    intro x
    unfold event
    split <;> simp_all
  have hN : Nu*a+Nw = avg (fun x => S v x*event u t x) := by
    rw [mul_comm]
    change a*avg _+avg _=_
    rw [← avg_scale,← avg_add]
    congr 1
    funext x
    have hw : S w x = S v x - a*S u x := by
      simp only [S,w,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    rw [hw]
    ring
  refine ⟨hprob,?_⟩
  change c*t-K/D ≤ _/p
  rw [le_div_iff₀ hp,← hN]
  calc
    _ = c*(t*p) + -(K/D)*p := by ring
    _ ≤ a*Nu+Nw := add_le_add (mul_le_mul hcu hnu (mul_nonneg ht hp.le) ha) hn
    _ = _ := by ring

end OMA.S_mo_434958
namespace OMA.S_mo_434958
open Finset
private def centered {d : ℕ} (u : Fin d → ℝ) (x : Cube d) := S u x ^2 - dot u u

private lemma centered_kurtosis : ∀ {d : ℕ} (u : Fin d → ℝ),
    avg (fun x => centered u x ^4) ≤ 27*(avg (fun x => centered u x ^2))^2
  | 0,u => by simp [centered,S,dot,avg,Finset.expect_eq_sum_div_card]
  | d+1,u => by
    let a := u 0
    let w (i : Fin d) := u i.succ
    let v := dot w w
    let b := avg (fun x => centered w x ^2)
    have hv : 0≤v := sum_nonneg fun i _ => mul_self_nonneg _
    have hb : 0≤b := avg_nonneg fun _ => sq_nonneg _
    have hprev := centered_kurtosis w
    have hnew (x : Cube d) (s : Bool) : centered u (Fin.cons s x) =
        centered w x + 2*a*sign s*S w x := by
      have hX : S u (Fin.cons s x) = a*sign s+S w x := by simp [S,Fin.sum_univ_succ,a,w]
      have hV : dot u u = a^2+dot w w := by simp [dot,Fin.sum_univ_succ,sq,a,w]
      unfold centered
      rw [hX,hV]
      cases s <;> simp [sign] <;> ring
    have hbnew : avg (fun x => centered u x ^2) = b+4*a^2*v := by
      rw [avg_split]
      calc
        _ = avg (fun x : Cube d => centered w x ^2 + (4*a^2)*(S w x)^2) := by
          congr 1; funext x; rw [hnew,hnew]; simp [sign]; ring
        _ = _ := by rw [avg_add,avg_scale,(moments w).1]
    have hX4 := (moments w).2
    have hmix : avg (fun x => centered w x^2 * S w x^2) ≤ 9*b*v := by
      have hcs := avg_cs (fun x => centered w x^2) (fun x => S w x^2)
      simp only [← pow_mul] at hcs
      apply le_of_sq_le_sq _ (by positivity)
      calc
        _ ≤ _ := hcs
        _ ≤ (27*b^2)*(3*v^2) :=
          mul_le_mul hprev hX4 (avg_nonneg fun x => by change 0 ≤ S w x ^4; positivity) (by positivity)
        _ = _ := by ring
    rw [hbnew,avg_split]
    calc
      _ = avg (fun x : Cube d => (centered w x ^4 + (24*a^2)*(centered w x^2 * S w x^2)) +
          (16*a^4)*(S w x)^4) := by
        congr 1; funext x; rw [hnew,hnew]; simp [sign]; ring
      _ ≤ (27*b^2 + (24*a^2)*(9*b*v))+(16*a^4)*(3*v^2) := by
        rw [avg_add,avg_add,avg_scale,avg_scale]
        exact add_le_add (add_le_add hprev (mul_le_mul_of_nonneg_left hmix (by positivity)))
          (mul_le_mul_of_nonneg_left hX4 (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg (show 0≤a^4 by positivity) (sq_nonneg v)]

private lemma quartic_minor (z : ℝ) :
    z+z^2-2*z^4 ≤ 2*(if 0≤z then 1 else 0 : ℝ) := by
  by_cases h : z^2≤1
  · split_ifs with hz
    · have : z≤1 := le_of_sq_le_sq (by nlinarith : z^2≤(1:ℝ)^2) zero_le_one
      nlinarith [show 0≤z^4 by positivity]
    · have : -1≤z := by nlinarith [sq_nonneg (z+1)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤1+z by linarith) (le_of_not_ge hz),
        show 0≤z^4 by positivity]
  · have h2 : z≤z^2 := by nlinarith [sq_nonneg (z-1)]
    have h4 : z^2 ≤ z^4 := by nlinarith [mul_nonneg (sq_nonneg z) (show 0≤z^2-1 by linarith)]
    split_ifs <;> nlinarith

private lemma critical {d : ℕ} (u v : Fin d → ℝ) (hu : dot u u=1) (hv : dot v v=1) :
    1/864 ≤ probability u 1 ∧ -Real.sqrt 864 ≤ conditional u v 1 := by
  let Y := centered u
  let D (x : Cube d) : ℝ := if 0≤Y x then 1 else 0
  let V := avg (fun x => Y x ^2)
  let p := probability u 1
  have hV : 0≤V := avg_nonneg fun _ => sq_nonneg _
  have hflip : avg (fun x => event u 1 (flip x)) = p := Fintype.expect_equiv flip _ _ fun _ => rfl
  have hD : avg D ≤ 2*p := by
    calc
      _ ≤ avg (fun x => event u 1 x + event u 1 (flip x)) := by
        apply avg_mono
        intro x
        dsimp [D,Y,centered,event]
        simp only [hu,flip_S]
        split_ifs <;> norm_num
        nlinarith [mul_pos (by linarith : 0<1-S u x) (by linarith : 0<1+S u x)]
      _ = _ := by rw [avg_add,hflip]; change p+p=2*p; ring
  have hmean : avg Y=0 := by
    change avg (fun x => S u x^2 - dot u u)=0
    simp_rw [sub_eq_add_neg]
    rw [avg_add,avg_const,(moments u).1,add_neg_cancel]
  have hk := centered_kurtosis u
  change avg (fun x => Y x^4)≤27*V^2 at hk
  have hmass : 1/864 ≤ p := by
    rcases eq_or_lt_of_le hV with h0 | hpos
    · have hall : ∀ x, Y x = 0 := by
        have he : ∑ x, Y x^2 = 0 := by
          have hh := h0.symm
          change (Finset.univ.expect (fun x => Y x^2)) = 0 at hh
          rw [Finset.expect_eq_sum_div_card,div_eq_zero_iff] at hh
          simpa using hh
        intro x
        have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (Y i))).mp he x (mem_univ _)
        simpa using hx
      have hD1 : avg D=1 := by simp only [D,hall,le_refl,if_true,avg_const]
      linarith
    · let s := Real.sqrt (108*V)
      have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
      have hs2 : s^2=108*V := Real.sq_sqrt (by positivity)
      have hs4 : s^4=108^2*V^2 := by nlinarith [congrArg (fun z : ℝ => z^2) hs2]
      have hpoint (x : Cube d) :
          s^3*Y x + s^2*(Y x)^2 + (-2)*(Y x)^4 ≤ (2*s^4)*D x := by
        have h := quartic_minor (Y x / s)
        simp only [le_div_iff₀ hs, zero_mul] at h
        change _ ≤ 2*D x at h
        field_simp [hs.ne'] at h
        nlinarith only [h]
      have havg := avg_mono hpoint
      rw [avg_add,avg_add,avg_scale,avg_scale,avg_scale,avg_scale,hmean,mul_zero,zero_add] at havg
      change s^2*V+ -2*avg (fun x => Y x^4) ≤ (2*s^4)*avg D at havg
      rw [hs2,hs4] at havg
      have hp : V^2 ≤ (864*p)*V^2 := by
        nlinarith only [havg,hk,mul_le_mul_of_nonneg_left hD (show 0≤2*108^2*V^2 by positivity)]
      have : 1≤864*p := (mul_le_mul_iff_left₀ (sq_pos_of_pos hpos)).mp (by simpa using hp)
      linarith
  have hp : 0<p := by linarith
  have hcs := avg_cs (S v) (event u 1)
  simp only [(moments v).1,hv,one_mul,event_sq] at hcs
  let N := avg (fun x => S v x *event u 1 x)
  change N^2 ≤ p at hcs
  have hs : (Real.sqrt 864)^2=864 := Real.sq_sqrt (by norm_num)
  have hn : -N≤Real.sqrt 864*p := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq,mul_pow,hs]
    nlinarith only [hcs,mul_nonneg (show 0≤864*p-1 by linarith) hp.le]
  refine ⟨hmass,?_⟩
  change -Real.sqrt 864 ≤ N/p
  rw [le_div_iff₀ hp]
  linarith

end OMA.S_mo_434958
namespace OMA.S_mo_434958
open Finset Set

private lemma positive_weights (m : ℕ) (t : ℝ) (ht : 1<t) (hm : t^2<(m:ℝ)) :
    ∃ u : Fin (m+1) → ℝ, (∀ i,0<u i) ∧ (∑ i, u i)=t ∧ dot u u=1 := by
  have hm0 : 0<(m:ℝ) := (sq_nonneg t).trans_lt hm
  let f (x : ℝ) := x^2+(t-x)^2/m
  have h0 : f 0 < 1 := by simpa [f,div_lt_one hm0] using hm
  have h1 : 1 < f 1 := by
    dsimp [f]
    have h := div_pos (sq_pos_of_pos (sub_pos.mpr ht)) hm0
    linarith
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (show Continuous f by dsimp [f]; fun_prop).continuousOn (show (1:ℝ) ∈ Icc (f 0) (f 1) from ⟨h0.le,h1.le⟩)
  have hx0 : 0<x := lt_of_le_of_ne hx.1 (fun he => (ne_of_lt h0) (he.symm ▸ hfx))
  let y := (t-x)/m
  have hy : 0<y := div_pos (sub_pos.mpr (hx.2.trans_lt ht)) hm0
  refine ⟨Fin.cons x (fun _ => y),?_,?_,?_⟩
  · intro i
    refine Fin.cases hx0 (fun _ => hy) i
  · simp [Fin.sum_univ_succ,y]
    field_simp
    ring
  · simp [dot,Fin.sum_univ_succ,y]
    dsimp [f] at hfx
    field_simp at hfx ⊢
    nlinarith

private lemma singleton_cap {d : ℕ} (u v : Fin d → ℝ) (hp : ∀ i, 0<u i) :
    0 < probability u (∑ i,u i) ∧ conditional u v (∑ i,u i) = ∑ i,v i := by
  classical
  let top : Cube d := fun _ => true
  have hval : S u top=∑ i,u i := by simp [S,top,sign]
  have hgate (x : Cube d) : event u (∑ i,u i) x = if x=top then 1 else 0 := by
    by_cases hx : x=top
    · simp [hx,hval,event]
    · have hlt : S u x < ∑ i,u i := by
        apply sum_lt_sum
        · intro j _
          cases x j <;> simp [sign,(hp j).le]
        · obtain ⟨j,hj⟩ : ∃ j, x j≠true := by
            by_contra! h
            exact hx (funext h)
          refine ⟨j, mem_univ _,?_⟩
          cases h : x j <;> simp_all [sign,(hp j)]
      simp [event,hlt.not_ge,hx]
  have hprob : probability u (∑ i,u i) = 1/(Fintype.card (Cube d):ℝ) := by
    simp [probability,avg,expect_eq_sum_div_card,hgate]
  have hnum : avg (fun x => S v x *event u (∑ i,u i) x) =
      (∑ i,v i) / Fintype.card (Cube d) := by
    simp [avg,expect_eq_sum_div_card,hgate,mul_ite,S,top,sign]
  rw [conditional,hnum,hprob]
  constructor
  · positivity
  · have hcp : (Fintype.card (Cube d):ℝ) ≠ 0 := by positivity
    field_simp

private lemma large (c t L : ℝ) (hc0 : 0≤c) (hc : c<1) (ht : 1<t) :
    ∃ d : ℕ, ∃ u v : Fin d → ℝ, dot u u=1 ∧ dot v v=1 ∧ dot u v=c ∧
      0<probability u t ∧ conditional u v t<L := by
  let s := Real.sqrt (1-c^2)
  have hs2 : 0<1-c^2 := by nlinarith [mul_pos (sub_pos.mpr hc) (show 0<1+c by linarith)]
  have hs : 0<s := Real.sqrt_pos.mpr hs2
  let b := (|c*t-L|+1)/s
  obtain ⟨m,hm⟩ := exists_nat_gt (t^2+b^2)
  have hmt : t^2<(m:ℝ) := by nlinarith [sq_nonneg b]
  obtain ⟨u,hu,hsum,hunit⟩ := positive_weights m t ht hmt
  let w (j : Fin (m+1)) := 1-t*u j
  let D := (m:ℝ)+1-t^2
  let h := Real.sqrt D
  have hD : 0<D := by dsimp [D]; linarith
  have hh : 0<h := Real.sqrt_pos.mpr hD
  have hh2 : h^2=D := Real.sq_sqrt hD.le
  have hcross : dot u w=0 := by
    calc
      _ = ∑ j, (u j-t*(u j*u j)) := sum_congr rfl fun j _ => by dsimp [w]; ring
      _ = (∑ j,u j)-t*dot u u := by simp [dot,sum_sub_distrib,← mul_sum]
      _ = _ := by rw [hsum,hunit]; ring
  have hws : ∑ j,w j = D := by simp [w,D,sum_sub_distrib,← mul_sum,hsum,sq]
  have hww : dot w w=D := by
    calc
      _ = ∑ j, ((1-(2*t)*u j) + t^2*(u j*u j)) := sum_congr rfl fun j _ => by dsimp [w]; ring
      _ = (m:ℝ)+1-(2*t)*(∑ j,u j)+t^2*dot u u := by simp [dot,sum_add_distrib,sum_sub_distrib,← mul_sum]
      _ = D := by rw [hsum,hunit]; dsimp [D]; ring
  let k := s/h
  let v (j : Fin (m+1)) := c*u j-k*w j
  have huv : dot u v=c := by
    calc
      _ = ∑ j, (c*(u j*u j)-k*(u j*w j)) := sum_congr rfl fun j _ => by dsimp [v]; ring
      _ = c*dot u u-k*dot u w := by simp [dot,sum_sub_distrib,← mul_sum]
      _ = _ := by rw [hunit,hcross]; ring
  have hv : dot v v=1 := by
    calc
      _ = ∑ j, ((c^2*(u j*u j)-(2*c*k)*(u j*w j)) + k^2*(w j*w j)) :=
        sum_congr rfl fun j _ => by dsimp [v]; ring
      _ = c^2*dot u u-(2*c*k)*dot u w+k^2*dot w w := by simp [dot,sum_sub_distrib,sum_add_distrib,← mul_sum]
      _ = _ := by
        rw [hunit,hcross,hww,←hh2]; dsimp [k]
        have he : s^2=1-c^2 := Real.sq_sqrt hs2.le
        field_simp
        nlinarith [congrArg (fun x : ℝ => x*h^2) he]
  obtain ⟨hp,hvmean⟩ := singleton_cap u v hu
  rw [hsum] at hp hvmean
  refine ⟨m+1,u,v,hunit,hv,huv,hp,?_⟩
  rw [hvmean]
  have hb : b<h := by
    have hbb : b^2<D := by dsimp [D]; nlinarith
    by_contra! hle
    nlinarith [pow_le_pow_left₀ hh.le hle 2]
  have hcL : c*t-L<s*h := by
    have := (div_lt_iff₀ hs).mp hb
    linarith [le_abs_self (c*t-L)]
  calc
    _ = c*t-k*D := by simp [v,sum_sub_distrib,← mul_sum,hsum,hws]
    _ = c*t-s*h := by rw [←hh2]; dsimp [k]; field_simp
    _ < L := by linarith

end OMA.S_mo_434958
namespace OMA.S_mo_434958
open Finset
private lemma bad : ∃ u v : Fin 2 → ℝ, dot u u=1 ∧ dot v v=1 ∧ dot u v=16/65 ∧
    ∀ t : ℝ, 0<t → t≤1/5 → probability u t=1/2 ∧ conditional u v t= -5/13 := by
  let u : Fin 2 → ℝ := ![4/5, 3/5]
  let v : Fin 2 → ℝ := ![-5/13,12/13]
  refine ⟨u,v,?_,?_,?_,?_⟩
  · norm_num [dot,u,Fin.sum_univ_two]
  · norm_num [dot,v,Fin.sum_univ_two]
  · norm_num [dot,u,v,Fin.sum_univ_two]
  intro t ht htle
  have hgate (x : Cube 2) : event u t x = if x 0 then 1 else 0 := by
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [event,S,Fin.sum_univ_two,u,sign,h0,h1] <;> linarith
  have hp : probability u t=1/2 := by
    rw [probability,avg_split]
    simp_rw [hgate]
    norm_num [avg_const]
  refine ⟨hp,?_⟩
  rw [conditional,hp,avg_split]
  simp_rw [hgate]
  norm_num [S,Fin.sum_univ_two,v,sign]
  rw [avg_split]
  norm_num [avg_const]

end OMA.S_mo_434958

theorem OMA.solution : type_of% @OMA.S_mo_434958.main :=
  ⟨OMA.S_mo_434958.bad, (fun _ u v c t hu hv hc hcu ht ht1 => OMA.S_mo_434958.general u v c t hu hv hc hcu ht ht1), (fun _ u v hu hv => OMA.S_mo_434958.critical u v hu hv), OMA.S_mo_434958.large⟩
