import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.NumberTheory.Niven
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

/-!
# Sparse halves for triangle-free strongly regular graphs

The theorem `sparse_half_of_strongly_regular` proves the Erdős bound for every
finite triangle-free strongly regular graph, including disconnected graphs and
small orders. In a putative counterexample we construct the negative-eigenvalue
projector, identify its integer rank with its trace, and restrict it to a
vertex neighborhood to lower-bound its rank by k. This proves the positive
integer parameter equation k=(q+1)c+q² and the Krein bound c≤q(q+1) needed
for the finite parameter analysis. The spectral feasibility argument draws
on Norman Biggs, "Strongly Regular Graphs with No Triangles", §§1–3
(https://arxiv.org/abs/0911.2160).

For an oriented path a-u-v, begin with the neighbors of u and v, omitting
u and v themselves. Remove a and add t neighbors of a outside the neighborhood
of v. The resulting set has 2k-3+t vertices and (k-2)(c-1)+t(2c-1) edges.
For arbitrary triangle-free graphs, `path_edge_count` expresses the two
cross-edge sums in common-neighbor counts. The theorem
`sparse_half_of_path_bounds` turns local upper bounds on those counts into
a sufficient condition using the three path degrees. In the regular examples,
taking t=9 gives 38 vertices and 105 edges for the M22 parameters, and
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


/-- Exact edge count for a path construction in any triangle-free graph.
P and B are the neighborhoods at u and v with the path vertices removed.
The added set T consists of neighbors of a outside the neighborhood of v. -/
theorem path_edge_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {a u v : V} (hav : a ≠ v)
    (hua : G.Adj u a) (huv : G.Adj u v) (T : Finset V)
    (hTC : T ⊆ G.neighborFinset a \ G.neighborFinset v) :
    let P := ((G.neighborFinset u).erase v).erase a
    let B := (G.neighborFinset v).erase u
    let C := fun (x y : V) => Fintype.card (G.commonNeighbors x y)
    (T ∪ (B ∪ P)).card = (G.degree u-2)+(G.degree v-1)+T.card ∧
      (G.induce (↑(T ∪ (B ∪ P)) : Set V)).edgeSet.ncard =
        (∑ x ∈ P, (C v x-1)) + ∑ w ∈ T, ((C u w-1)+C v w) := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  let P := A.erase a
  let C := fun (x y : V) => Fintype.card (G.commonNeighbors x y)
  change (T ∪ (B ∪ P)).card = _ ∧ (G.induce (↑(T ∪ (B ∪ P)) : Set V)).edgeSet.ncard =
    (∑ x ∈ P, (C v x-1)) + ∑ w ∈ T, ((C u w-1)+C v w)
  have huv' := (G.mem_neighborFinset _ _).mpr huv
  have hvu := (G.mem_neighborFinset _ _).mpr huv.symm
  have ha : a ∈ A := Finset.mem_erase.mpr ⟨hav,(G.mem_neighborFinset _ _).mpr hua⟩
  have hB : #B = G.degree v-1 := by dsimp only [B]; rw [Finset.card_erase_of_mem hvu]; rfl
  have hP : #P = G.degree u-2 := by
    dsimp only [P]
    rw [Finset.card_erase_of_mem ha]
    dsimp only [A]
    rw [Finset.card_erase_of_mem huv',G.card_neighborFinset_eq_degree]
    omega
  have huA {x : V} (hx : x ∈ A) : G.Adj u x :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
  have hvB {x : V} (hx : x ∈ B) : G.Adj v x :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
  have hva : ¬ G.Adj v a := fun e => not_adj_of_cliqueFree_three hTF huv e (huA ha)
  have hfilter (x y : V) :
      #((G.neighborFinset x).filter (G.Adj y)) = C x y := by
    have heq : (G.neighborFinset x).filter (G.Adj y) = (G.commonNeighbors x y).toFinset := by
      ext z; simp [SimpleGraph.mem_commonNeighbors]
    rw [heq,Set.toFinset_card]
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
  have hBPdeg (x : V) (hx : x ∈ P) : #(B.filter (G.Adj x)) = C v x-1 := by
    have hxA := Finset.mem_of_mem_erase hx
    have hm : u ∈ (G.neighborFinset v).filter (G.Adj x) := Finset.mem_filter.mpr ⟨hvu, (huA hxA).symm⟩
    dsimp only [B]
    rw [Finset.filter_erase, Finset.card_erase_of_mem hm, hfilter v x]
  have hzero (x : V) (hx : x ∈ P) : #(P.filter (G.Adj x)) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hind (fun _ hy => huA (Finset.mem_of_mem_erase hy)) x hx
  have hbase := sum_adj_union_indep G hBP (hind (fun _ hy => hvB hy))
  rw [Finset.sum_congr rfl hBPdeg, Finset.sum_congr rfl hzero] at hbase
  have hUDeg (w : V) (hw : w ∈ T) : #((B ∪ P).filter (G.Adj w)) = (C u w-1)+C v w := by
    obtain ⟨haw, hnuw, hnvw, _, _⟩ := hpath hw
    have hBu : u ∉ (G.neighborFinset v).filter (G.Adj w) := by
      intro hy; exact hnuw (Finset.mem_filter.mp hy).2.symm
    have hAv : v ∉ (G.neighborFinset u).filter (G.Adj w) := by
      intro hy; exact hnvw (Finset.mem_filter.mp hy).2.symm
    have hPa : a ∈ A.filter (G.Adj w) := Finset.mem_filter.mpr ⟨ha,haw.symm⟩
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hBP.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hBc : #(B.filter (G.Adj w)) = C v w := by
      dsimp only [B]
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem hBu, hfilter v w]
    have hAc : #(A.filter (G.Adj w)) = C u w := by
      dsimp only [A]
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem hAv, hfilter u w]
    have hPc : #(P.filter (G.Adj w)) = C u w-1 := by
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
  constructor
  · rw [Finset.card_union_of_disjoint hTU,Finset.card_union_of_disjoint hBP,hB,hP]
    omega
  · have he := two_mul_induce_edgeSet_ncard G (T ∪ (B ∪ P))
    rw [sum_adj_union_indep G hTU (hind (fun _ hw => (hpath hw).1)), hswap,
      Finset.sum_congr rfl hUDeg, hbase] at he
    simp only [Finset.sum_const_zero,add_zero] at he
    omega

/-- A path with bounded nonedge codegrees at its two middle-edge endpoints
produces a set with explicit size and edge bounds. Degrees may vary throughout
the graph. Setting both lower bounds to zero gives an upper-bound test. -/
theorem path_witness_of_codegree_bounds {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {a u v : V} (hav : a ≠ v)
    (hua : G.Adj u a) (huv : G.Adj u v) {lu cu lv cv t : ℕ}
    (hu : ∀ w, u ≠ w → ¬G.Adj u w →
      lu ≤ Fintype.card (G.commonNeighbors u w) ∧ Fintype.card (G.commonNeighbors u w) ≤ cu)
    (hv : ∀ w, v ≠ w → ¬G.Adj v w →
      lv ≤ Fintype.card (G.commonNeighbors v w) ∧ Fintype.card (G.commonNeighbors v w) ≤ cv)
    (ht : t ≤ G.degree a-cv) :
    ∃ S : Set V, S.ncard = (G.degree u-2)+(G.degree v-1)+t ∧
      (G.degree u-2)*(lv-1)+t*((lu-1)+lv) ≤ (G.induce S).edgeSet.ncard ∧
      (G.induce S).edgeSet.ncard ≤ (G.degree u-2)*(cv-1)+t*((cu-1)+cv) := by
  classical
  let P := ((G.neighborFinset u).erase v).erase a
  let B := (G.neighborFinset v).erase u
  let C := fun (x y : V) => Fintype.card (G.commonNeighbors x y)
  let R := G.neighborFinset a \ G.neighborFinset v
  have hva : ¬G.Adj v a := fun e => not_adj_of_cliqueFree_three hTF huv e hua
  have hcardR : #R = G.degree a-C v a := by
    have hh : G.neighborFinset v ∩ G.neighborFinset a = (G.commonNeighbors v a).toFinset := by
      ext z; simp [SimpleGraph.mem_commonNeighbors]
    dsimp only [R,C]
    rw [Finset.card_sdiff, G.card_neighborFinset_eq_degree,hh,Set.toFinset_card]
  have hcap : C v a ≤ cv := (hv a hav.symm hva).2
  obtain ⟨T,hT,ht'⟩ := Finset.exists_subset_card_eq (show t ≤ #R by omega)
  have hp : #P=G.degree u-2 := by
    have ha : a ∈ (G.neighborFinset u).erase v := Finset.mem_erase.mpr ⟨hav,(G.mem_neighborFinset _ _).mpr hua⟩
    dsimp only [P]
    rw [Finset.card_erase_of_mem ha,Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv),
      G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨hs,he⟩ := path_edge_count G hTF hav hua huv T hT
  change #(T ∪ (B ∪ P)) = _ at hs
  change (G.induce (↑(T ∪ (B ∪ P)) : Set V)).edgeSet.ncard =
     (∑ x ∈ P,(C v x-1)) + ∑ w ∈ T,((C u w-1)+C v w) at he
  have base (x : V) (hx : x ∈ P) : lv-1 ≤ C v x-1 ∧ C v x-1 ≤ cv-1 := by
    have hx' := Finset.mem_of_mem_erase (s := (G.neighborFinset u).erase v) hx
    have hux := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx')
    have hna := fun (e : G.Adj v x) => not_adj_of_cliqueFree_three hTF huv e hux
    obtain ⟨hl,hh⟩ := hv x (Finset.ne_of_mem_erase hx').symm hna
    exact ⟨Nat.sub_le_sub_right hl 1,Nat.sub_le_sub_right hh 1⟩
  have addend (w : V) (hw : w ∈ T) :
      (lu-1)+lv ≤ (C u w-1)+C v w ∧ (C u w-1)+C v w ≤ (cu-1)+cv := by
    have hwR := Finset.mem_sdiff.mp (hT hw)
    have haw := (G.mem_neighborFinset _ _).mp hwR.1
    have hvw : ¬ G.Adj v w := fun e => hwR.2 ((G.mem_neighborFinset _ _).mpr e)
    have huw : ¬ G.Adj u w := fun e => not_adj_of_cliqueFree_three hTF hua haw e
    have hwu : u ≠ w := fun heq => hvw (heq ▸ huv.symm)
    have hwv : v ≠ w := fun heq => hva (heq ▸ haw.symm)
    obtain ⟨hul,huu⟩ := hu w hwu huw
    obtain ⟨hvl,hvu⟩ := hv w hwv hvw
    exact ⟨Nat.add_le_add (Nat.sub_le_sub_right hul _) hvl,Nat.add_le_add (Nat.sub_le_sub_right huu _) hvu⟩
  refine ⟨(↑(T ∪ (B ∪ P)) : Set V), ?_, ?_, ?_⟩
  · rw [Set.ncard_coe_finset,hs,ht']
  · rw [he]
    simpa [hp,ht'] using Nat.add_le_add (Finset.sum_le_sum (fun x hx => (base x hx).1))
      (Finset.sum_le_sum (fun w hw => (addend w hw).1))
  · rw [he]
    simpa [hp,ht'] using Nat.add_le_add (Finset.sum_le_sum (fun x hx => (base x hx).2))
      (Finset.sum_le_sum (fun w hw => (addend w hw).2))

/-- A sufficient condition for a sparse half in a general triangle-free graph.
Only the three path degrees and the upper bounds on common-neighbor counts
at u and v enter the two integer tests. -/
theorem sparse_half_of_path_bounds {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3) {a u v : V} (hav : a ≠ v)
    (hua : G.Adj u a) (huv : G.Adj u v) {cu cv t : ℕ}
    (hu : ∀ w, u ≠ w → ¬G.Adj u w → Fintype.card (G.commonNeighbors u w) ≤ cu)
    (hv : ∀ w, v ≠ w → ¬G.Adj v w → Fintype.card (G.commonNeighbors v w) ≤ cv)
    (ht : t ≤ G.degree a-cv)
    (hsize : (G.degree u-2)+(G.degree v-1)+t = Fintype.card V/2)
    (hedges : 50*((G.degree u-2)*(cv-1)+t*((cu-1)+cv)) ≤ Fintype.card V^2) :
    ∃ S : Set V, S.ncard = Fintype.card V/2 ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
  obtain ⟨S,hs,_,he⟩ := path_witness_of_codegree_bounds G hTF hav hua huv (lu := 0) (lv := 0)
    (fun w hn ha => ⟨Nat.zero_le _,hu w hn ha⟩) (fun w hn ha => ⟨Nat.zero_le _,hv w hn ha⟩) ht
  exact ⟨S,hs.trans hsize,(Nat.mul_le_mul_left 50 he).trans hedges⟩

/-- Strong regularity fixes both endpoint codegrees, so the lower and upper
edge bounds of the path construction coincide. -/
theorem path_neighborhood_witness {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c t : ℕ} (h : G.IsSRGWith n k 0 c)
    (hTF : G.CliqueFree 3) (hn : 0 < n) (hk : 2 ≤ k) (ht : t ≤ k-c) :
    ∃ S : Set V, S.ncard = (k-2)+(k-1)+t ∧
      (G.induce S).edgeSet.ncard = (k-2)*(c-1)+t*((c-1)+c) := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (h.card.trans_gt hn)
  have hd : (G.neighborFinset u).card = k := h.regular u
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u).erase v).card by
    rw [Finset.card_erase_of_mem hv]; omega)
  have H (x y : V) (hne : x ≠ y) (hna : ¬G.Adj x y) :
      c ≤ Fintype.card (G.commonNeighbors x y) ∧ Fintype.card (G.commonNeighbors x y) ≤ c := by
    rw [h.of_not_adj hne hna]; exact ⟨le_rfl,le_rfl⟩
  obtain ⟨S,hs,hl,hh⟩ := path_witness_of_codegree_bounds G hTF (Finset.ne_of_mem_erase ha)
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase ha)) ((G.mem_neighborFinset _ _).mp hv)
    (H u) (H v) (t := t) (by simpa only [h.regular a] using ht)
  exact ⟨S,by simpa only [h.regular u,h.regular v] using hs,
    by simpa only [h.regular u] using hh.antisymm hl⟩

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


set_option maxHeartbeats 1500000 in
/-- The negative-eigenvalue projector has integral trace. Its restriction to
an independent neighborhood is positive definite, so its rank is at least k. -/
private theorem negative_projection_multiplicity {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c : ℕ} (h : G.IsSRGWith n k 0 c) (hTF : G.CliqueFree 3)
    (hn : 0 < n) (hc : 0 < c) {r : ℝ} (hr : 0 < r) (hrk : r < k)
    (hparam : ((n:ℝ)-1-k)*c = (k:ℝ)*(k-1))
    (hroot : r^2+c*r+c=k) :
    ∃ m : ℕ, k ≤ m ∧ (2*r+c)*m = ((n:ℝ)-1)*r+k := by
  classical
  let A := G.adjMatrix ℝ
  let I : Matrix V V ℝ := 1
  let J : Matrix V V ℝ := fun _ _ => 1
  let b := ((k:ℝ)-r)/n
  let d := 2*r+c
  let B := r • I-A+b • J
  let P := d⁻¹ • B
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hbp : 0 < b := div_pos (sub_pos.mpr hrk) hn'
  have hdp : 0 < d := by dsimp [d]; positivity
  have hbn : b*n=(k:ℝ)-r := div_mul_cancel₀ _ hn'.ne'
  have hE : (c:ℝ)*n=((k:ℝ)-r)^2+d*(k-r) := by
    dsimp [d]
    linear_combination hparam + hroot
  have hE2 : (c:ℝ) = b*(k-r)+d*b := by
    apply mul_right_cancel₀ (b := (n:ℝ)) hn'.ne'
    calc
      (c:ℝ)*n = ((k:ℝ)-r)*(b*n)+d*(b*n) := by rw [hbn,pow_two] at *; exact hE
      _ = (b*(k-r)+d*b)*n := by ring
  have hJcoef : (c:ℝ)+2*r*b-2*k*b+n*b^2=d*b := by linear_combination hE2 + b*hbn
  have hIcoef : r^2 + ((k:ℝ)-c) = d*r := by dsimp [d]; linarith only [hroot]
  have hC : Gᶜ.adjMatrix ℝ = J-I-A := by
    ext i j
    change Gᶜ.adjMatrix ℝ i j = (1-(1 : Matrix V V ℝ) i j)-G.adjMatrix ℝ i j
    by_cases hij : i = j
    · subst j; simp
    · by_cases ha : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj,hij,ha,Matrix.one_apply]
  have hAA : A*A = ((k:ℝ)-c) • I - (c:ℝ) • A + (c:ℝ) • J := by
    have hh := h.matrix_eq (α := ℝ)
    simp only [pow_two,zero_smul,add_zero,hC] at hh
    change A*A=k • I+c • (J-I-A) at hh
    rw [hh]
    ext i j
    change k • I i j + c • (J i j - I i j - A i j) =
      ((k:ℝ)-c)*I i j - c*A i j + c*J i j
    simp only [nsmul_eq_mul]; ring
  have hAJ : A*J = (k:ℝ) • J := by
    ext i j
    change (G.adjMatrix ℝ * J) i j = (k:ℝ)*1
    rw [G.adjMatrix_mul_apply]
    change (∑ _ ∈ G.neighborFinset i, (1:ℝ)) = _
    simp [h.regular i]
  have hJA : J*A = (k:ℝ) • J := by
    ext i j
    change (J * G.adjMatrix ℝ) i j = (k:ℝ)*1
    rw [G.mul_adjMatrix_apply]
    change (∑ _ ∈ G.neighborFinset j, (1:ℝ)) = _
    simp [h.regular j]
  have hJJ : J*J = (n:ℝ) • J := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _ : V, (1:ℝ)*1) = (n:ℝ)*1
    simp [h.card]
  have hBB : B*B=d • B := by
    dsimp only [B]
    simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hAA,hAJ,hJA,hJJ,
      show A*I=A from mul_one _, show I*A=A from one_mul _, show I*J=J from one_mul _,
      show J*I=J from mul_one _, show I*I=I from one_mul _]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    have hAcoef : -(2*r)-(c:ℝ) = -d := by dsimp [d]; ring
    linear_combination I i j * hIcoef + J i j * hJcoef + A i j * hAcoef
  have hP : IsIdempotentElem P := by
    change (d⁻¹ • B)*(d⁻¹ • B)=d⁻¹ • B
    rw [smul_mul_assoc,mul_smul_comm,hBB,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hdp.ne',mul_one]
  have hf : IsIdempotentElem P.toLin' := hP.map Matrix.toLinAlgEquiv'
  have htr : P.trace = (P.rank:ℝ) := by
    calc
      P.trace = (Module.finrank ℝ (LinearMap.range P.toLin') : ℝ) := by
        simpa only [Matrix.trace_toLin'_eq] using ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hf).trace
      _ = _ := by rw [Matrix.toLin'_apply']; rfl
  have hdiag (i : V) : P i i = d⁻¹*(r+b) := by
    change d⁻¹*(r*(1 : Matrix V V ℝ) i i - G.adjMatrix ℝ i i + b*1)=_
    simp
  have htrval : P.trace=(n:ℝ)*(d⁻¹*(r+b)) := by simp [Matrix.trace,Matrix.diag,hdiag,h.card,nsmul_eq_mul]
  have hmul : d*(P.rank:ℝ)=((n:ℝ)-1)*r+k := by
    rw [← htr,htrval]
    field_simp [hdp.ne']
    nlinarith only [hbn]
  refine ⟨P.rank, ?_, hmul⟩
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (h.card.trans_gt hn)
  let W := G.neighborSet u
  let Jw : Matrix W W ℝ := fun _ _ => 1
  have hpJ : Jw.PosSemidef := by
    have := Matrix.posSemidef_vecMulVec_self_star (fun _ : W => (1:ℝ))
    convert this using 1
    ext i j
    simp [Jw,Matrix.vecMulVec]
  have hsub : P.submatrix (fun v : W => v.val) (fun v : W => v.val) =
      d⁻¹ • (r • (1 : Matrix W W ℝ) + b • Jw) := by
    ext i j
    have hna : ¬G.Adj i.val j.val :=
      fun e => not_adj_of_cliqueFree_three hTF i.property e j.property
    change d⁻¹*(r*(1 : Matrix V V ℝ) i.val j.val-G.adjMatrix ℝ i.val j.val+b*1)
      = d⁻¹*(r*(1 : Matrix W W ℝ) i j+b*1)
    by_cases hij : i = j
    · subst j; simp [SimpleGraph.adjMatrix_apply,Matrix.one_apply]
    · have hval : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simp [SimpleGraph.adjMatrix_apply,hna,Matrix.one_apply,hij,hval]
  have hw := ((Matrix.PosDef.one.smul hr).add_posSemidef (hpJ.smul hbp.le)).smul (inv_pos.mpr hdp)
  have hle := Matrix.rank_submatrix_le P (fun v : W => v.val) (fun v : W => v.val)
  rw [hsub,Matrix.rank_of_isUnit _ hw.isUnit] at hle
  have hcw : Fintype.card W = k := (G.card_neighborSet_eq_degree u).trans (h.regular u)
  simpa only [hcw] using hle

/-- The trace equation makes the positive root rational in a counterexample.
It is integral over the integers and therefore an integer. The rank lower
bound gives the Krein inequality by the strongly regular parameter identity. -/
private theorem integral_krein_of_trace {n k c m : ℕ} {r : ℝ}
    (hc : 0 < c) (hkc : c < k) (hsmall : 2*k+1 < n)
    (hparam : ((n:ℝ)-1-k)*c = (k:ℝ)*(k-1))
    (hr : 0 < r) (hroot : r^2 + c*r + c = k)
    (hm : k ≤ m) (htrace : (2*r+c)*m = ((n:ℝ)-1)*r+k) :
    ∃ q : ℕ, 0 < q ∧ k = (q+1)*c+q^2 ∧ c ≤ q*(q+1) := by
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hsm : 2*(k:ℝ)+1 < n := by exact_mod_cast hsmall
  have hd : 2*(m:ℝ)-((n:ℝ)-1) ≠ 0 := by
    intro hz
    have hmc : (m:ℝ) ≤ (m:ℝ)*c := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hc1)]
    have hz' := congrArg (fun y : ℝ => y*r) hz
    nlinarith only [htrace,hmc,hz',hz,hsm]
  have hrat : ∃ p : ℚ, r = (p : ℝ) := by
    refine ⟨((k:ℚ)-m*c)/(2*(m:ℚ)-((n:ℚ)-1)), ?_⟩
    push_cast
    apply (eq_div_iff hd).2
    nlinarith only [htrace]
  have hint : IsIntegral ℤ r := by
    let p := Polynomial.X^2 + Polynomial.C (c:ℤ)*Polynomial.X + Polynomial.C ((c:ℤ)-k)
    refine ⟨p, (Polynomial.isMonicOfDegree_add_add_two (c:ℤ) ((c:ℤ)-k)).monic, ?_⟩
    simp [p]
    linarith
  obtain ⟨z,hz⟩ := hint.exists_int_iff_exists_rat.mp hrat
  have hzpos : (0:ℤ) < z := by exact_mod_cast (hz ▸ hr : 0 < (z:ℝ))
  lift z to ℕ using hzpos.le with q hq
  have hrq : r = (q:ℝ) := by simpa using hz
  have hqr : 0 < (q:ℝ) := hrq ▸ hr
  have hkn : (0:ℝ) < k := by exact_mod_cast (lt_trans hc hkc)
  have hdpos : 0 < 2*r+c := by linarith
  have hmr : (k:ℝ) ≤ m := by exact_mod_cast hm
  have H : 0 ≤ ((n:ℝ)-1)*r+k-k*(2*r+c) := by nlinarith only [htrace, mul_nonneg hdpos.le (sub_nonneg.mpr hmr)]
  have hfac : (r^2+r-c)*(c+r-1)*k =
      (c:ℝ)*(((n:ℝ)-1)*r+k-k*(2*r+c)) := by
    linear_combination -r*hparam + (k:ℝ)*r*hroot
  have hf := (hfac.trans_ge (mul_nonneg (by positivity) H))
  have hb : 0 ≤ r^2+r-c := by
    have hp : 0 < (c:ℝ)+r-1 := by linarith
    by_contra! hh
    exact (not_lt_of_ge hf) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hh hp) hkn)
  refine ⟨q, by exact_mod_cast hqr, ?_, ?_⟩
  · have : (k:ℝ) = (r+1)*c+r^2 := by linarith only [hroot]
    rw [hrq] at this
    exact_mod_cast this
  · have : (c:ℝ) ≤ r*(r+1) := by nlinarith only [hb]
    rw [hrq] at this
    exact_mod_cast this

private theorem spectral_parameters_of_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k c : ℕ} (h : G.IsSRGWith n k 0 c) (hTF : G.CliqueFree 3)
    (hH : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > Fintype.card V^2) :
    0 < c ∧ ∃ q : ℕ, 0 < q ∧ k = (q+1)*c+q^2 ∧ c ≤ q*(q+1) := by
  classical
  have hmin := twelve_le_card G hTF hH
  rw [h.card] at hmin
  have hn : 0 < n := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (h.card.trans_gt hn)
  have hdc : (G.neighborSet v).ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (G.card_neighborSet_eq_degree v).trans (h.regular v)
  have hsmall := five_mul_deg_lt_two_mul_card G hTF hH v
  rw [hdc,h.card] at hsmall
  have hhe : 2*G.edgeSet.ncard=n*k := by
    have he : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [he, ← G.sum_degrees_eq_twice_card_edges]
    calc
      (∑ v : V, G.degree v) = ∑ _v : V, k := Finset.sum_congr rfl (fun x _ => h.regular x)
      _ = n*k := by simp [h.card]
  have hdens := eight_hundred_mul_edges_gt G hTF hH
  rw [h.card] at hdens
  have hpd : n*(73*n) < n*(400*k) := by nlinarith only [hdens,hhe]
  have hd := Nat.lt_of_mul_lt_mul_left hpd
  have hk2 : 2 < k := by omega
  have hgap : 2*k+1 < n := by omega
  have hp := h.param_eq G hn
  rw [Nat.sub_zero] at hp
  have hc : 0 < c := by
    by_contra! hz
    have : c = 0 := by omega
    rw [this,Nat.mul_zero] at hp
    rcases Nat.mul_eq_zero.mp hp with h0 | h0 <;> omega
  have hkc : c < k := by
    by_contra! hge
    have hmul := Nat.mul_le_mul_left (n-k-1) hge
    have hlt := Nat.mul_lt_mul_of_pos_right (show k-1 < n-k-1 by omega) (show 0 < k by omega)
    nlinarith only [hp,hmul,hlt]
  have hpar : ((n:ℝ)-1-k)*c=(k:ℝ)*(k-1) := by
    have hh : ((n-k-1:ℕ):ℝ)*c=(k:ℝ)*((k-1:ℕ):ℝ) := by exact_mod_cast hp.symm
    rw [Nat.cast_sub (by omega : 1 ≤ n-k), Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hh
    linarith only [hh]
  let D : ℝ := (c:ℝ)^2+4*((k:ℝ)-c)
  let r := (Real.sqrt D-c)/2
  have hkc' : (c:ℝ) < k := by exact_mod_cast hkc
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hD : 0 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (c:ℝ)]
  have hs := Real.sq_sqrt hD
  have hsig : (c:ℝ) < Real.sqrt D := by
    by_contra! hle
    have hh := mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (Nat.cast_nonneg (α := ℝ) c) (Real.sqrt_nonneg D))
    dsimp only [D] at hs
    nlinarith only [hh,hs,hkc']
  have hr : 0 < r := by dsimp [r]; linarith
  have hroot : r^2+c*r+c=k := by
    dsimp only [D] at hs
    dsimp only [r]
    nlinarith only [hs]
  have hrk : r < k := by
    nlinarith only [hroot,hc1,sq_nonneg r,mul_nonneg (sub_nonneg.mpr hc1) hr.le]
  obtain ⟨m,hm,ht⟩ := negative_projection_multiplicity G h hTF hn hc hr hrk hpar hroot
  exact ⟨hc,integral_krein_of_trace hc hkc hgap hpar hr hroot hm ht⟩

/-- The Erdős 128 bound for every finite triangle-free strongly regular graph,
given its strongly regular parameters and triangle-freeness. -/
theorem sparse_half_of_strongly_regular {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n k l c : ℕ} (h : G.IsSRGWith n k l c) (hTF : G.CliqueFree 3) :
    ∃ S : Set V, S.ncard = n/2 ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2 := by
  classical
  have hzero : G.IsSRGWith n k 0 c := by
    refine ⟨h.card,h.regular,?_,h.of_not_adj⟩
    intro v w hvw
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun x => ?_⟩
    obtain ⟨hvx,hwx⟩ := G.mem_commonNeighbors.mp x.property
    exact not_adj_of_cliqueFree_three hTF hvw hwx hvx
  by_contra! hbad
  have hH (T : Set V) (ht : 2*T.ncard+1 ≥ Fintype.card V) :
      50*(G.induce T).edgeSet.ncard > Fintype.card V^2 := by
    rw [h.card] at ht ⊢
    obtain ⟨S,hST,hs⟩ := T.exists_subset_card_eq (show n/2 ≤ T.ncard by omega)
    have hedge : (G.induce S).edgeSet.ncard ≤ (G.induce T).edgeSet.ncard := by
      simpa only [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using
        Fintype.card_le_of_embedding (G.induceHomOfLE hST).mapEdgeSet
    exact (hbad S hs).trans_le (Nat.mul_le_mul_left 50 hedge)
  obtain ⟨hc,q,hq,hk,hc'⟩ := spectral_parameters_of_counterexample G hzero hTF hH
  obtain ⟨S,hs,he⟩ := sparse_half_of_spectral_parameters G hzero hq hc hk hc' hTF
  exact (not_lt_of_ge he) (hbad S hs)

/-- A regular triangle-free counterexample must have two distinct nonedges
with different numbers of common neighbors. -/
theorem regular_counterexample_has_variable_codegree {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hTF : G.CliqueFree 3) (hbad : ∀ S : Set V, S.ncard = Fintype.card V / 2 →
       Fintype.card V^2 < 50*(G.induce S).edgeSet.ncard) :
    ∃ x y u v : V, x ≠ y ∧ ¬G.Adj x y ∧ u ≠ v ∧ ¬G.Adj u v ∧
      Fintype.card (G.commonNeighbors x y) < Fintype.card (G.commonNeighbors u v) := by
  classical
  by_contra! hflat
  have hconst : ∃ c : ℕ, ∀ x y : V, x ≠ y → ¬ G.Adj x y →
      Fintype.card (G.commonNeighbors x y) = c := by
    by_cases hne : ∃ x y : V, x ≠ y ∧ ¬G.Adj x y
    · obtain ⟨x,y,hxy,hnxy⟩ := hne
      refine ⟨Fintype.card (G.commonNeighbors x y), fun u v huv hnuv => ?_⟩
      exact (hflat x y u v hxy hnxy huv hnuv).antisymm (hflat u v x y huv hnuv hxy hnxy)
    · exact ⟨0,fun x y hxy hnxy => False.elim (hne ⟨x,y,hxy,hnxy⟩)⟩
  obtain ⟨c,hc⟩ := hconst
  have hsrg : G.IsSRGWith (Fintype.card V) k 0 c := by
    refine ⟨rfl,hreg,?_,fun x y hxy => hc x y hxy⟩
    intro u v huv
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun z => ?_⟩
    obtain ⟨huz,hvz⟩ := G.mem_commonNeighbors.mp z.property
    exact not_adj_of_cliqueFree_three hTF huv hvz huz
  obtain ⟨S,hs,he⟩ := sparse_half_of_strongly_regular G hsrg hTF
  exact (not_lt_of_ge he) (hbad S hs)

end Erdos128Regular

#print axioms Erdos128Regular.sparse_half_of_strongly_regular
#print axioms Erdos128Regular.regular_counterexample_has_variable_codegree
#print axioms Erdos128Regular.sparse_half_of_path_bounds
