import Packing
import LocalCRT
import LogLogGain

namespace Erdos101Quartic
open Finset

/-- A finite product of odd primes small enough to fit yields an explicit gain
in four-rich lines on a quartic sampled at consecutive integer abscissae. -/
theorem grid_of_prime_product (P : Finset ℕ) (n : ℕ)
    (hp : ∀ p∈P, p.Prime ∧ 2<p) (hsize : 8*(∏ p∈P,p)≤n) :
    ∃ (A B : ℝ) (L : Finset Line),
      (n:ℝ)*(∏ p∈P,(1+(p:ℝ)⁻¹))≤8192*L.card ∧
      ∀ l∈L, (hits A B 0 0 (range n) l).card=4 := by
  let W := ∏ p∈P,p
  have hpW : 0 < W := Finset.prod_pos (fun p h => (hp p h).1.pos)
  let _ : NeZero W := ⟨hpW.ne'⟩
  let k := n/(4*W)
  have h8 : 8*W≤n := hsize
  have hk : 0<k := Nat.div_pos (by omega) (by positivity)
  have fit : 4*k*W≤n := by
    have hd := Nat.div_mul_le_self n (4*W)
    change n/(4*W)*(4*W)≤n at hd
    dsimp [k]
    nlinarith only [hd]
  have cover : n ≤ 8*k*W := by
    have hd := Nat.lt_mul_div_succ n (by positivity : 0<4*W)
    change n < 4*W*(k+1) at hd
    have hw : W≤k*W := Nat.le_mul_of_pos_left _ hk
    nlinarith only [hd,hw]
  obtain ⟨R,hR,good⟩ := residue_crt P hp
  have posR : 0<R.card := hR ▸ Finset.prod_pos (fun p h => Nat.mul_pos (hp p h).1.pos (by omega))
  obtain ⟨A,B,L,hL,rich⟩ := pack_lifts hk fit R (card_pos.mp posR) good
  refine ⟨A,B,L,?_,rich⟩
  let G := ∏ p∈P,(1+(p:ℝ)⁻¹)
  have hG : 0≤G := Finset.prod_nonneg (fun p h => by positivity)
  have heq : (W:ℝ)^2*G=(R.card:ℝ) := by
    rw [hR]
    dsimp [W,G]
    push_cast
    rw [← Finset.prod_pow, ←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have ne : (p:ℝ)≠0 := by exact_mod_cast (hp p h).1.ne_zero
    field_simp
  have lo : (n:ℝ)≤8*(k:ℝ)*W := by exact_mod_cast cover
  have hi : (R.card:ℝ)*k ≤ 1024*(W:ℝ)*L.card := by exact_mod_cast hL
  change (n:ℝ)*G≤8192*L.card
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hpW : (0:ℝ)<W)).mp
  calc
    (W:ℝ)*((n:ℝ)*G) ≤ (W:ℝ)*(8*(k:ℝ)*W*G) := by gcongr
    _ = 8*((R.card:ℝ)*k) := by rw [←heq]; ring
    _ ≤ _ := by linarith only [hi]

/-- For every n ≥ 128 this constructs an n-point quartic grid with at least
n(log log n − log 4)/24576 four-rich lines. -/
theorem grid_loglog_explicit (n : ℕ) (hn : 128≤n) :
    ∃ (A B : ℝ) (L : Finset Line),
      (n:ℝ)*(Real.log (Real.log (n:ℝ))-Real.log 4) ≤ 24576*L.card ∧
      ∀ l∈L, (hits A B 0 0 (range n) l).card=4 := by
  obtain ⟨y,_,fit,gain⟩ := explicit_loglog_gain n hn
  obtain ⟨A,B,L,rich,hL⟩ := grid_of_prime_product (oddPrimesThrough y) n
    (fun p h => (mem_filter.mp h).2) fit
  refine ⟨A,B,L,?_,hL⟩
  have q := mul_le_mul_of_nonneg_left gain (by positivity : (0:ℝ) ≤ n)
  linarith only [q,rich]

/-- The lower bound can also be stated without an additive term. -/
theorem grid_loglog_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (A B : ℝ) (L : Finset Line),
      (n:ℝ)*Real.log (Real.log (n:ℝ)) ≤ 49152*L.card ∧
      ∀ l∈L, (hits A B 0 0 (range n) l).card=4 := by
  have lim : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop (128:ℕ),lim.eventually_ge_atTop (2*Real.log 4)] with n hn hlog
  obtain ⟨A,B,L,hL,rich⟩ := grid_loglog_explicit n hn
  refine ⟨A,B,L,?_,rich⟩
  have hnlog := mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ)≤n)
  linarith only [hnlog,hL]

end Erdos101Quartic
#print axioms Erdos101Quartic.grid_loglog_eventually
#print axioms Erdos101Quartic.grid_loglog_explicit
