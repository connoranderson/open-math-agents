import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Sparse halves for triangle-free strongly regular graphs

The main theorem, `sparse_half_of_spectral_parameters`, uses the positive
integral spectral parameters k = (q+1)c + q² and the Krein bound c ≤ q(q+1)
as explicit hypotheses. The concrete 77- and 100-vertex theorems require only
triangle-freeness and the stated strongly regular parameters.

For an oriented path a-u-v, begin with the neighbors of u and v, omitting
u and v themselves. Remove a and add t neighbors of a outside the neighborhood
of v. The resulting set has 2k-3+t vertices and (k-2)(c-1)+t(2c-1) edges.
Taking t=9 gives 38 vertices and 105 edges for the M22 parameters, and
50 vertices and 199 edges for the Higman–Sims parameters.

Alexander Razborov proved the strongly regular case in §4.4 of "More about
sparse halves in triangle-free graphs" (https://arxiv.org/abs/2104.09406).
That paper obtained a 199-edge Higman–Sims half by optimization. The common
path construction below counts both witnesses directly from the parameters.
The exclusions use @iskamag's merged density bound from reduction R2,
Mathlib's strongly regular parameter identity and the Clebsch construction
in Razborov's proof.
-/
namespace Erdos128Regular
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2

/-- A triangle-free strongly regular counterexample with degree at least two
must have more than 2(k-1)/9 common neighbors for each distinct nonadjacent pair. -/
theorem common_neighbor_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c : ℕ} (h : G.IsSRGWith n k 0 c) (hk : 2 ≤ k)
    (hTF : G.CliqueFree 3)
    (hH : ∀ S : Set V, 2*S.ncard + 1 ≥ Fintype.card V →
        50*(G.induce S).edgeSet.ncard > Fintype.card V^2) : 2*(k-1) < 9*c := by
  classical
  have hn : 0 < n := by have hmin := twelve_le_card G hTF hH; rw [h.card] at hmin; omega
  have hp := h.param_eq G hn
  simp only [Nat.sub_zero] at hp
  have he : 2*G.edgeSet.ncard = n*k := by
    have hc : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [hc, ← G.sum_degrees_eq_twice_card_edges]
    calc
      (∑ v : V, G.degree v) = ∑ _v : V, k := Finset.sum_congr rfl (fun v _ => h.regular v)
      _ = n*k := by simp [h.card]
  have hd := eight_hundred_mul_edges_gt G hTF hH
  rw [h.card] at hd
  by_contra! hc
  have hmul := Nat.mul_le_mul_left (n-k-1) hc
  have hbound : 9*k*(k-1) ≤ (2*(n-k-1))*(k-1) := by nlinarith only [hp, hmul]
  have hsmall : 9*k ≤ 2*(n-k-1) :=
    Nat.le_of_mul_le_mul_right hbound (by omega)
  have hnlarge : 11*k ≤ 2*n := by omega
  have hsq := Nat.mul_le_mul_left n hnlarge
  nlinarith only [hsq, he, hd, Nat.zero_le (n^2)]

/-- Under the standard integer spectral parametrization of triangle-free
strongly regular graphs, only q = 1 or q = 2 can survive the density bound
when q is positive. -/
theorem spectral_parameter_lt_three {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c q : ℕ} (h : G.IsSRGWith n k 0 c)
    (hk : k = (q+1)*c + q^2) (hc : c ≤ q*(q+1))
    (hTF : G.CliqueFree 3)
    (hH : ∀ S : Set V, 2*S.ncard + 1 ≥ Fintype.card V →
        50*(G.induce S).edgeSet.ncard > Fintype.card V^2) : q < 3 := by
  by_contra! hq
  have hquad : 2 ≤ q^2 := by nlinarith
  have hk2 : 2 ≤ k := by omega
  have hbad := common_neighbor_floor G h hk2 hTF hH
  have hcalc := Nat.mul_le_mul_right c hq
  have hqm : q ≤ q^2-2 := by nlinarith [Nat.sub_add_cancel hquad]
  have hs : k-1+1 = k := by omega
  nlinarith only [hbad, hcalc, hqm, Nat.sub_add_cancel hquad, hs, hk, hc]
/-- Razborov's two-neighborhood half for the Clebsch parameters needs only
the three parameters, with no graph isomorphism or classification. -/
theorem half_for_clebsch_parameters {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 16 5 0 2) (hTF : G.CliqueFree 3) :
    ∃ S : Set V, S.ncard = 8 ∧ (G.induce S).edgeSet.ncard = 4 := by
  classical
  have hpos : 0 < Fintype.card V := by rw [h.card]; decide
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hpos
  have hdeg (w : V) : (G.neighborFinset w).card = 5 := h.regular w
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by rw [hdeg]; decide)
  have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp hv
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  have hA : A.card = 4 := by simp [A, Finset.card_erase_of_mem hv, hdeg]
  have hvu : u ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr huv.symm
  have hB : B.card = 4 := by simp [B, Finset.card_erase_of_mem hvu, hdeg]
  have ha {w : V} (hw : w ∈ A) : G.Adj u w :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw)
  have hb {w : V} (hw : w ∈ B) : G.Adj v w :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hw hbw
    exact not_adj_of_cliqueFree_three hTF huv (hb hbw) (ha hw)
  have hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact not_adj_of_cliqueFree_three hTF (ha hx) hxy (ha hy)
  have hz (x : V) (hx : x ∈ B) : (B.filter (G.Adj x)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hxy
    exact not_adj_of_cliqueFree_three hTF (hb hx) hxy (hb hy)
  have hone (w : V) (hw : w ∈ B) : (A.filter (G.Adj w)).card = 1 := by
    have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
    have hnaw : ¬ G.Adj u w := fun hadj => not_adj_of_cliqueFree_three hTF huv (hb hw) hadj
    have hf : (G.neighborFinset u).filter (G.Adj w) = (G.commonNeighbors u w).toFinset := by
      ext x
      simp [SimpleGraph.mem_commonNeighbors]
    have hvf : v ∈ (G.neighborFinset u).filter (G.Adj w) := Finset.mem_filter.mpr ⟨hv, (hb hw).symm⟩
    dsimp only [A]
    rw [Finset.filter_erase, Finset.card_erase_of_mem hvf, hf, Set.toFinset_card,
      h.of_not_adj hne hnaw]
  refine ⟨(↑(A ∪ B) : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdis, hA, hB]
  · have hx := two_mul_induce_edgeSet_ncard G (A ∪ B)
    rw [sum_adj_union_indep G hdis hind, Finset.sum_congr rfl hone, Finset.sum_congr rfl hz] at hx
    simp [hB] at hx
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- The proposed parameters (66,13,0,3) are impossible. Over the field with
seven elements the matrix A + 5I + J has square zero and trace four. -/
theorem no_srg_66 {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 66 13 0 3) : False := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let A : Matrix V V (ZMod 7) := G.adjMatrix (ZMod 7)
  let J : Matrix V V (ZMod 7) := fun _ _ => 1
  let I : Matrix V V (ZMod 7) := 1
  have hc : Gᶜ.adjMatrix (ZMod 7) = J-I-A := by
    ext i j
    change Gᶜ.adjMatrix (ZMod 7) i j = (1-(1 : Matrix V V (ZMod 7)) i j)-G.adjMatrix (ZMod 7) i j
    by_cases hij : i = j
    · subst j; simp [A,J,I,SimpleGraph.adjMatrix_apply]
    · by_cases ha : G.Adj i j <;> simp [A,J,I,SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj,hij,ha,Matrix.one_apply]
  have haa : A*A = 13 • I + 3 • (J-I-A) := by
    simpa only [A,I,pow_two,zero_smul,add_zero,hc] using h.matrix_eq (α := ZMod 7)
  have haj : A*J = 13 • J := by
    ext i j
    change (G.adjMatrix (ZMod 7) * J) i j = 13 • (1 : ZMod 7)
    rw [G.adjMatrix_mul_apply]
    change (∑ _ ∈ G.neighborFinset i, (1 : ZMod 7)) = _
    simp [h.regular i]
  have hja : J*A = 13 • J := by
    ext i j
    change (J * G.adjMatrix (ZMod 7)) i j = 13 • (1 : ZMod 7)
    rw [G.mul_adjMatrix_apply]
    change (∑ _ ∈ G.neighborFinset j, (1 : ZMod 7)) = _
    simp [h.regular j]
  have hjj : J*J = 66 • J := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _ : V, (1 : ZMod 7)*1) = 66 • (1 : ZMod 7)
    simp [h.card]
  let B := A + 5 • I + J
  have hcalc : B^2 = 35 • I + 7 • A + 105 • J := by
    dsimp only [B]
    simp only [pow_two,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,haa,haj,hja,hjj,
      show A*I=A from mul_one _, show I*A=A from one_mul _, show J*I=J from mul_one _,
      show I*J=J from one_mul _, show I*I=I from one_mul _]
    abel
  have hb : B^2 = 0 := by
    rw [hcalc]
    ext i j
    change 35 • I i j + 7 • A i j + 105 • J i j = 0
    simp only [nsmul_eq_mul]
    rw [show ((35 : ℕ) : ZMod 7) = 0 by decide, show ((7 : ℕ) : ZMod 7) = 0 by decide,
      show ((105 : ℕ) : ZMod 7) = 0 by decide]
    simp
  have htr : B.trace = 0 :=
    isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent (show IsNilpotent B from ⟨2,hb⟩))
  have ht : B.trace = (66 : ZMod 7) * 6 := by
    have hdiag (v : V) : B v v = 6 := by
      change G.adjMatrix (ZMod 7) v v + 5 • ((1 : Matrix V V (ZMod 7)) v v) + 1 = 6
      simp <;> decide
    simp [Matrix.trace,Matrix.diag,hdiag,h.card,nsmul_eq_mul]
  rw [ht] at htr
  exact (by decide : (66 : ZMod 7) * 6 ≠ 0) htr

/-- With positive integral spectral parameters and the usual Krein bound, the
degree cutoff, minimum order, parameter identity, two-neighborhood half
and characteristic-seven obstruction leave two numerical triples.
This list is a necessary condition only. -/
theorem remaining_parameter_triples {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c q : ℕ} (h : G.IsSRGWith n k 0 c)
    (hq : 0 < q) (hc0 : 0 < c) (hk : k = (q+1)*c + q^2) (hc : c ≤ q*(q+1))
    (hTF : G.CliqueFree 3)
    (hH : ∀ S : Set V, 2*S.ncard + 1 ≥ Fintype.card V →
        50*(G.induce S).edgeSet.ncard > Fintype.card V^2) :
    (n,k,c) ∈ ([(77,16,4), (100,22,6)] : List (ℕ × ℕ × ℕ)) := by
  have hmin := twelve_le_card G hTF hH
  rw [h.card] at hmin
  have hp := h.param_eq G (by omega)
  rw [Nat.sub_zero] at hp
  have hq3 := spectral_parameter_lt_three G h hk hc hTF hH
  have hk2 : 2 ≤ k := by nlinarith [Nat.mul_le_mul (show 1 ≤ q+1 by omega) hc0]
  have hcodeg := common_neighbor_floor G h hk2 hTF hH
  have h16 : ¬ (n = 16 ∧ k = 5 ∧ c = 2) := by
    rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨S, hs, he⟩ := half_for_clebsch_parameters G h hTF
    have hmany := hH S (by rw [hs, h.card]; decide)
    rw [he, h.card] at hmany
    omega
  have h66 : ¬ (n = 66 ∧ k = 13 ∧ c = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact no_srg_66 G h
  clear hTF hH h
  interval_cases q <;> norm_num at hc hk <;> interval_cases c <;>
    norm_num at hk <;> subst k <;> simp_all <;> omega


/-- For a path a-u-v, take the two endpoint-deleted neighborhoods at u and v,
remove a, then add t vertices from N(a) outside N(v). The three parts are
independent, and strong regularity determines all three cross-edge counts. -/
theorem path_neighborhood_witness {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c t : ℕ} (h : G.IsSRGWith n k 0 c)
    (hTF : G.CliqueFree 3) (hn : 0 < n) (hk : 2 ≤ k) (ht : t ≤ k-c) :
    ∃ S : Set V, S.ncard = (k-2)+(k-1)+t ∧
      (G.induce S).edgeSet.ncard = (k-2)*(c-1)+t*((c-1)+c) := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (h.card.trans_gt hn)
  have hdeg (x : V) : (G.neighborFinset x).card = k := h.regular x
  obtain ⟨v, huv'⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by rw [hdeg]; omega)
  have huv := (G.mem_neighborFinset _ _).mp huv'
  have hvu := (G.mem_neighborFinset _ _).mpr huv.symm
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  have hA : #A = k-1 := by dsimp only [A]; rw [Finset.card_erase_of_mem huv', hdeg]
  have hB : #B = k-1 := by dsimp only [B]; rw [Finset.card_erase_of_mem hvu, hdeg]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < #A by omega)
  let P := A.erase a
  have hP : #P = k-2 := by dsimp only [P]; rw [Finset.card_erase_of_mem ha, hA]; omega
  have huA {x : V} (hx : x ∈ A) : G.Adj u x :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
  have hvB {x : V} (hx : x ∈ B) : G.Adj v x :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
  have hav : a ≠ v := Finset.ne_of_mem_erase ha
  have hva : ¬ G.Adj v a := fun e => not_adj_of_cliqueFree_three hTF huv e (huA ha)
  have hinter (x y : V) (hne : x ≠ y) (hna : ¬ G.Adj x y) :
      #(G.neighborFinset x ∩ G.neighborFinset y) = c := by
    have heq : G.neighborFinset x ∩ G.neighborFinset y = (G.commonNeighbors x y).toFinset := by
      ext z; simp [SimpleGraph.mem_commonNeighbors]
    rw [heq, Set.toFinset_card, h.of_not_adj hne hna]
  have hfilter (x y : V) (hne : x ≠ y) (hna : ¬ G.Adj x y) :
      #((G.neighborFinset x).filter (G.Adj y)) = c := by
    have heq : (G.neighborFinset x).filter (G.Adj y) = G.neighborFinset x ∩ G.neighborFinset y := by
      ext z; simp
    rw [heq, hinter x y hne hna]
  let C := G.neighborFinset a \ G.neighborFinset v
  have hC : #C = k-c := by dsimp only [C]; rw [Finset.card_sdiff, hdeg, hinter v a hav.symm hva]
  obtain ⟨T, hTC, hT⟩ := Finset.exists_subset_card_eq (show t ≤ #C by omega)
  have hpath {w : V} (hw : w ∈ T) :
      G.Adj a w ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ w ≠ u ∧ w ≠ v := by
    have hwc := Finset.mem_sdiff.mp (hTC hw)
    have haw := (G.mem_neighborFinset _ _).mp hwc.1
    have hvw : ¬ G.Adj v w := fun e => hwc.2 ((G.mem_neighborFinset _ _).mpr e)
    exact ⟨haw, fun e => not_adj_of_cliqueFree_three hTF (huA ha) haw e, hvw,
      fun he => hvw (he ▸ huv.symm), fun he => hva (he ▸ haw.symm)⟩
  have hind {x : V} {F : Finset V} (hf : ∀ y ∈ F, G.Adj x y) :
      ∀ p ∈ F, ∀ q ∈ F, ¬ G.Adj p q := by
    intro p hp q hq hpq
    exact not_adj_of_cliqueFree_three hTF (hf p hp) hpq (hf q hq)
  have hBP : Disjoint B P := by
    apply Finset.disjoint_left.mpr
    intro w hw hp
    exact not_adj_of_cliqueFree_three hTF huv (hvB hw) (huA (Finset.mem_of_mem_erase hp))
  have hTU : Disjoint T (B ∪ P) := by
    apply Finset.disjoint_left.mpr
    intro w hw hwp
    rcases Finset.mem_union.mp hwp with hb | hp
    · exact (hpath hw).2.2.1 (hvB hb)
    · exact (hpath hw).2.1 (huA (Finset.mem_of_mem_erase hp))
  have hBPdeg (x : V) (hx : x ∈ P) : #(B.filter (G.Adj x)) = c-1 := by
    have hxA := Finset.mem_of_mem_erase hx
    have hne : v ≠ x := (Finset.ne_of_mem_erase hxA).symm
    have hna : ¬ G.Adj v x := fun e => not_adj_of_cliqueFree_three hTF huv e (huA hxA)
    have hm : u ∈ (G.neighborFinset v).filter (G.Adj x) := Finset.mem_filter.mpr ⟨hvu, (huA hxA).symm⟩
    dsimp only [B]
    rw [Finset.filter_erase, Finset.card_erase_of_mem hm, hfilter v x hne hna]
  have hzero (x : V) (hx : x ∈ P) : #(P.filter (G.Adj x)) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hind (fun _ hy => huA (Finset.mem_of_mem_erase hy)) x hx
  have hbase := sum_adj_union_indep G hBP (hind (fun _ hy => hvB hy))
  rw [Finset.sum_congr rfl hBPdeg, Finset.sum_congr rfl hzero] at hbase
  have hUDeg (w : V) (hw : w ∈ T) : #((B ∪ P).filter (G.Adj w)) = (c-1)+c := by
    obtain ⟨haw, hnuw, hnvw, hwu, hwv⟩ := hpath hw
    have hBu : u ∉ (G.neighborFinset v).filter (G.Adj w) := by
      intro hy; exact hnuw (Finset.mem_filter.mp hy).2.symm
    have hAv : v ∉ (G.neighborFinset u).filter (G.Adj w) := by
      intro hy; exact hnvw (Finset.mem_filter.mp hy).2.symm
    have hPa : a ∈ A.filter (G.Adj w) := Finset.mem_filter.mpr ⟨ha,haw.symm⟩
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hBP.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hBc : #(B.filter (G.Adj w)) = c := by
      dsimp only [B]
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem hBu, hfilter v w hwv.symm hnvw]
    have hAc : #(A.filter (G.Adj w)) = c := by
      dsimp only [A]
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem hAv, hfilter u w hwu.symm hnuw]
    have hPc : #(P.filter (G.Adj w)) = c-1 := by
      dsimp only [P]
      rw [Finset.filter_erase, Finset.card_erase_of_mem hPa, hAc]
    rw [hBc,hPc]
    omega
  have hswap : (∑ x ∈ B ∪ P, #(T.filter (G.Adj x))) =
      ∑ w ∈ T, #((B ∪ P).filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by
      by_cases hxy : G.Adj x w
      · simp [hxy, hxy.symm]
      · have hyx : ¬ G.Adj w x := fun hy => hxy hy.symm
        simp only [if_neg hxy, if_neg hyx]
  refine ⟨(↑(T ∪ (B ∪ P)) : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hTU,
      Finset.card_union_of_disjoint hBP,hT,hB,hP]
    omega
  · have he := two_mul_induce_edgeSet_ncard G (T ∪ (B ∪ P))
    rw [sum_adj_union_indep G hTU (hind (fun _ hw => (hpath hw).1)), hswap,
      Finset.sum_congr rfl hUDeg, hbase] at he
    simp [hT,hP] at he
    omega

/-- A 38-vertex sparse half from the parameters of the M22 graph. -/
theorem half_for_m22_parameters {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 77 16 0 4) (hTF : G.CliqueFree 3) :
    ∃ S : Set V, S.ncard = 38 ∧ (G.induce S).edgeSet.ncard = 105 := by
  exact path_neighborhood_witness G (t := 9) h hTF (by decide) (by decide) (by decide)

/-- A 50-vertex sparse half from the parameters of the Higman–Sims graph. -/
theorem half_for_higman_sims_parameters {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 100 22 0 6) (hTF : G.CliqueFree 3) :
    ∃ S : Set V, S.ncard = 50 ∧ (G.induce S).edgeSet.ncard = 199 := by
  exact path_neighborhood_witness G (t := 9) h hTF (by decide) (by decide) (by decide)

/-- Every triangle-free strongly regular graph supplied with the positive
integral spectral parameters and Krein inequality used in Razborov §4.4 has
a sparse half with the rounded-down cardinality in the Erdős problem. -/
theorem sparse_half_of_spectral_parameters {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c q : ℕ} (h : G.IsSRGWith n k 0 c)
    (hq : 0 < q) (hc0 : 0 < c) (hk : k = (q+1)*c + q^2) (hc : c ≤ q*(q+1))
    (hTF : G.CliqueFree 3) :
    ∃ S : Set V, S.ncard = n/2 ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2 := by
  classical
  have hex : ∃ T : Set V, 2*T.ncard+1 ≥ Fintype.card V ∧
      50*(G.induce T).edgeSet.ncard ≤ Fintype.card V^2 := by
    by_contra! hh
    have hr := remaining_parameter_triples G h hq hc0 hk hc hTF hh
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · obtain ⟨S,hs,he⟩ := half_for_m22_parameters G h hTF
      have hbad := hh S (by rw [hs,h.card] <;> decide)
      rw [he,h.card] at hbad
      omega
    · obtain ⟨S,hs,he⟩ := half_for_higman_sims_parameters G h hTF
      have hbad := hh S (by rw [hs,h.card] <;> decide)
      rw [he,h.card] at hbad
      omega
  obtain ⟨T,hT,he⟩ := hex
  rw [h.card] at hT he
  obtain ⟨S,hST,hs⟩ := T.exists_subset_card_eq (show n/2 ≤ T.ncard by omega)
  have hedge : (G.induce S).edgeSet.ncard ≤ (G.induce T).edgeSet.ncard := by
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
      Fintype.card_le_of_embedding (G.induceHomOfLE hST).mapEdgeSet
  exact ⟨S,hs,(Nat.mul_le_mul_left 50 hedge).trans he⟩

end Erdos128Regular

#print axioms Erdos128Regular.half_for_m22_parameters
#print axioms Erdos128Regular.half_for_higman_sims_parameters
#print axioms Erdos128Regular.sparse_half_of_spectral_parameters
