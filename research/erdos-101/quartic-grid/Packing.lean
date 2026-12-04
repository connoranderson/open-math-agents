import Lift
import Geometry

namespace Erdos101Quartic
open Finset

private theorem value_from_quotient {W a b : ℕ}
    (z : (a:ZMod W)=(b:ZMod W)) (same : a/W=b/W) : a=b := by
  have re : a%W=b%W := (ZMod.natCast_eq_natCast_iff a b W).mp z
  calc
    a = a%W+W*(a/W) := (Nat.mod_add_div a W).symm
    _ = b := by rw [re,same,Nat.mod_add_div]

/-- A fixed pair of moment residues reduces the number of possible exact
moment pairs by two powers of the modulus. -/
theorem pack_lifts {W k n : ℕ} [NeZero W] (hk : 0 < k) (hn : 4*k*W≤n)
    (R : Finset (ZMod W × ZMod W × ZMod W × ZMod W)) (nonemptyR : R.Nonempty)
    (good : ∀ r∈R, r.1+r.2.1+r.2.2.1+r.2.2.2=0 ∧
      r.1^2+r.2.1^2+r.2.2.1^2+r.2.2.2^2= -4) :
    ∃ (A B : ℝ) (L : Finset Line),
      R.card*k≤1024*W*L.card ∧ ∀ l∈L, (hits A B 0 0 (range n) l).card=4 := by
  classical
  obtain ⟨U,sz,valid⟩ := lift_family (k:=k) R good
  let bins := range (16*k) ×ˢ range (64*k^2*W)
  let key (q : Quad) := (q.sum/W,q.squares/W)
  let fiber (j : ℕ×ℕ) := U.filter (fun q => key q=j)
  have wp : 0 < W := NeZero.pos W
  have bnonempty : bins.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by positivity),mem_range.mpr (by positivity)⟩⟩
  have maps (q : Quad) (hq : q∈U) : key q∈bins := by
    obtain ⟨⟨ab,bc,cd⟩,hd,_,_⟩ := valid q hq
    let N := 4*k*W
    change q.d<N at hd
    have hc := cd.trans hd
    have hb := bc.trans hc
    have ha := ab.trans hb
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul wp).mpr
      have le : q.sum<4*N := by unfold Quad.sum; omega
      convert le using 1
      dsimp [N]
      ring
    · apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul wp).mpr
      have sq {v : ℕ} (hv : v<N) : v^2<N^2 := Nat.pow_lt_pow_left hv (by decide)
      have le : q.squares<4*N^2 := by
        unfold Quad.squares
        have := sq ha; have := sq hb; have := sq hc; have := sq hd
        omega
      convert le using 1
      dsimp [N]
      ring
  obtain ⟨j,_,maxi⟩ := bins.exists_max_image (fun j => (fiber j).card) bnonempty
  have budget := card_le_mul_card_image_of_maps_to maps (fiber j).card maxi
  have sizeBins : bins.card=1024*k^3*W := by simp [bins]; ring
  rw [sz,sizeBins] at budget
  have positiveU : 0 < R.card*k^4 := Nat.mul_pos (card_pos.mpr nonemptyR) (pow_pos hk 4)
  have nf : (fiber j).Nonempty := by
    apply card_pos.mp
    by_contra! bad
    rw [show (fiber j).card=0 by omega,zero_mul] at budget
    omega
  obtain ⟨q0,hq0⟩ := nf
  obtain ⟨h0,he0⟩ := mem_filter.mp hq0
  have val (q : Quad) (hq : q∈fiber j) : q.ordered ∧
      (∀ i : Fin 4, q.pin i∈range n) ∧ q.onQuarticLine (-(q0.sum:ℝ)) (q0.cross:ℝ) 0 0 := by
    obtain ⟨hu,he⟩ := mem_filter.mp hq
    obtain ⟨ord,hd,s,t⟩ := valid q hu
    obtain ⟨_,_,s0,t0⟩ := valid q0 h0
    have eq := he.trans he0.symm
    have es := value_from_quotient (s.trans s0.symm) (congrArg Prod.fst eq)
    have et := value_from_quotient (t.trans t0.symm) (congrArg Prod.snd eq)
    have ident (v : Quad) : v.sum^2=v.squares+2*v.cross := by dsimp [Quad.sum,Quad.squares,Quad.cross]; ring
    have a := ident q
    rw [es,et] at a
    have ec : q.cross=q0.cross := by have := ident q0; omega
    refine ⟨ord,?_,?_⟩
    · intro i
      obtain ⟨ab,bc,cd⟩ := ord
      apply mem_range.mpr
      fin_cases i <;> simp [Quad.pin] <;> omega
    · rw [←es,←ec]
      exact realize q
  obtain ⟨L,hl,rich⟩ := lines_of_quads (fiber j) val
  refine ⟨-(q0.sum:ℝ),q0.cross,L,?_,rich⟩
  rw [hl]
  apply Nat.le_of_mul_le_mul_right (c:=k^3) _ (by positivity)
  convert budget using 1 <;> ring

end Erdos101Quartic

#print axioms Erdos101Quartic.pack_lifts
