import Primitive
import RootLabel

namespace Erdos101Quartic
open Finset

private noncomputable def reference (m : ℕ) : ℕ := m +
  if h : ∃ r : ℕ, r < m ∧ m ∣ cyclo r then h.choose else 0

private theorem reference_root {m : ℕ} (existsRoot : ∃ r : ℕ, r < m ∧ m ∣ cyclo r) :
    m ≤ reference m ∧ m ∣ cyclo (reference m) := by
  unfold reference
  rw [dif_pos existsRoot]
  refine ⟨by omega,?_⟩
  have ident (r : ℕ) : cyclo (m+r)=cyclo r+m*(m+2*r+1) := by unfold cyclo; ring
  rw [ident]
  exact Nat.dvd_add existsRoot.choose_spec.2 (dvd_mul_right ..)

private def firstCoord (a b : ℕ) := a/(a.gcd b)
private def secondCoord (a b : ℕ) := b/(a.gcd b)
private def reducedNorm (a b : ℕ) := qnorm (firstCoord a b) (secondCoord a b)

private noncomputable def unitLabel (a b : ℕ) :=
  let m := reducedNorm a b
  rootLabel (reference m) m (residue m (firstCoord a b) (secondCoord a b))

noncomputable def divisorLabel (a b : ℕ) := (a.gcd b)*unitLabel a b

private theorem normalize {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    let g := a.gcd b
    let u := firstCoord a b
    let v := secondCoord a b
    0<g ∧ 0<u ∧ 0<v ∧ u.Coprime v ∧ g*u=a ∧ g*v=b ∧
      qnorm a b=g^2*reducedNorm a b := by
  let g := a.gcd b
  let u := firstCoord a b
  let v := secondCoord a b
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have gu : g*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gv : g*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu : 0<u := by by_contra! hz; rw [show u=0 by omega,Nat.mul_zero] at gu; omega
  have hv : 0<v := by by_contra! hz; rw [show v=0 by omega,Nat.mul_zero] at gv; omega
  refine ⟨gp,hu,hv,Nat.coprime_div_gcd_div_gcd gp,gu,gv,?_⟩
  change qnorm a b=g^2*qnorm u v
  rw [← gu,← gv]; unfold qnorm; ring

private theorem unit_spec {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    let m := reducedNorm a b
    let z := unitLabel a b
    0 < m ∧ z*(m/z)=m ∧ z.Coprime (m/z) := by
  obtain ⟨_,hu,hv,cop,_,_,_⟩ := normalize ha hb
  let m := reducedNorm a b
  have mp : 0 < m := by dsimp [m,reducedNorm,qnorm]; positivity
  let _ : NeZero m := ⟨mp.ne'⟩
  let r := residue m (firstCoord a b) (secondCoord a b)
  have root : m∣cyclo r := residue_root cop rfl
  have small : r < m := ZMod.val_lt _
  obtain ⟨base,hR⟩ := reference_root (m:=m) ⟨r,small,root⟩
  obtain ⟨eq,hc,_,_⟩ := rootLabel_spec mp (small.le.trans base) hR root
  exact ⟨mp,eq,hc⟩

private theorem recover {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    let K := qnorm a b
    let label := divisorLabel a b
    label∣K ∧ K≠0 ∧ label.gcd (K/label)=a.gcd b := by
  let g := a.gcd b
  let m := reducedNorm a b
  let z := unitLabel a b
  let h := m/z
  obtain ⟨gp,_,_,_,_,_,scale⟩ := normalize ha hb
  obtain ⟨mp,eq,cop⟩ := unit_spec ha hb
  have pm : 0 < z*h := eq.symm ▸ mp
  have zp : 0 < z := Nat.pos_of_mul_pos_right pm
  have fact : qnorm a b=(g*z)*(g*h) := by
    calc
      _ = g^2*m := scale
      _ = g^2*(z*h) := congrArg (g^2*·) eq.symm
      _ = _ := by ring
  change g*z ∣ qnorm a b ∧ qnorm a b≠0 ∧ (g*z).gcd (qnorm a b/(g*z))=g
  rw [fact]
  have hp : 0 < h := Nat.pos_of_mul_pos_left pm
  refine ⟨dvd_mul_right ..,by positivity,?_⟩
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos gp zp),Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one]

theorem divisorLabel_injective {a b c d K : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h1 : qnorm a b=K) (h2 : qnorm c d=K) (same : divisorLabel a b=divisorLabel c d) :
    a=c ∧ b=d := by
  obtain ⟨_,_,g1⟩ := recover ha hb
  obtain ⟨_,_,g2⟩ := recover hc hd
  rw [h1,same] at g1
  rw [h2] at g2
  have ge : a.gcd b=c.gcd d := g1.symm.trans g2
  obtain ⟨gp,hua,hvb,cop1,ga,gb,s1⟩ := normalize ha hb
  obtain ⟨gp',huc,hvd,cop2,gc,gd,s2⟩ := normalize hc hd
  have me : reducedNorm a b=reducedNorm c d := by
    rw [h1] at s1
    rw [h2,← ge] at s2
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (s1.symm.trans s2)
  unfold divisorLabel at same
  rw [←ge] at same
  have ze := Nat.eq_of_mul_eq_mul_left gp same
  let m := reducedNorm a b
  have mp : 0 < m := (unit_spec ha hb).1
  let _ : NeZero m := ⟨mp.ne'⟩
  let u := firstCoord a b; let v := secondCoord a b
  let u' := firstCoord c d; let v' := secondCoord c d
  have n1 : qnorm u v=m := rfl
  have n2 : qnorm u' v'=m := me.symm
  let r := residue m u v; let s := residue m u' v'
  have hx : m∣cyclo r := residue_root cop1 n1
  have hy : m∣cyclo s := residue_root cop2 n2
  have hr : r < m := ZMod.val_lt _
  have hs : s < m := ZMod.val_lt _
  obtain ⟨base,hR⟩ := reference_root (m:=m) ⟨r,hr,hx⟩
  unfold unitLabel at ze
  rw [←me] at ze
  have rs := rootLabel_injective mp base hr hs hR hx hy ze
  obtain ⟨su,sv⟩ := positive_pair_unique hua hvb huc hvd cop1 cop2 n1 n2 rs
  exact ⟨ga.symm.trans ((congrArg₂ (·*·) ge su).trans gc),
         gb.symm.trans ((congrArg₂ (·*·) ge sv).trans gd)⟩

/-- Positive ordered representations by x²+xy+y² inject into divisors of K. -/
theorem norm_reps_le_divisors {K : ℕ} (A : Finset (ℕ×ℕ))
    (valid : ∀ x∈A, 0<x.1 ∧ 0<x.2 ∧ qnorm x.1 x.2=K) : A.card≤K.divisors.card := by
  apply card_le_card_of_injOn (fun x => divisorLabel x.1 x.2)
  · intro x hx
    obtain ⟨ha,hb,he⟩ := valid x hx
    obtain ⟨dv,pos,_⟩ := recover ha hb
    exact Nat.mem_divisors.mpr (he ▸ And.intro dv pos)
  · intro x hx y hy eq
    obtain ⟨ha,hb,h1⟩ := valid x hx
    obtain ⟨hc,hd,h2⟩ := valid y hy
    exact Prod.ext_iff.mpr (divisorLabel_injective ha hb hc hd h1 h2 eq)

end Erdos101Quartic

#print axioms Erdos101Quartic.norm_reps_le_divisors
