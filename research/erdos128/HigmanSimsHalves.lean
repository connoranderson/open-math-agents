import OMAReductions.R_Erdos128_erdos_128_R2
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Sparse halves of the Higman–Sims graph and graphs mapping to it

Every half of a graph with strongly regular parameters (100,22,0,6) spans at
least 175 edges. The same lower bound applies to fractional vertex weights in
[0,1] with total weight 50. The proof uses the symmetric matrix
C = 10A + 80I − 3J and the identity C² = 100C.

In the Higman–Sims graph, the first 50 vertices attain 175. The coordinates
come from P. R. Hafner, “On the Graphs of Hoffman-Singleton and Higman-Sims,”
Definition 2, Theorem 1 and Remark 4 (https://www.math.auckland.ac.nz/~hafner/his.pdf).
The Erdős 128 desk note by @sanchan on 2026-11-28 identified the 175-edge
Hoffman–Singleton partition in its weighted search. Here Lean checks every
adjacency against Hafner's equations and verifies the degrees and codegrees.

For a graph on n vertices mapping homomorphically to this template, the
Erdős 128 bound holds whenever the largest fiber has size b with 175b ≤ 2n.
Both coordinate halves induce 7-regular graphs. In a larger color class of
the source, every vertex therefore has at most 7b same-color neighbors.
The argument applies to nonuniform blowups and to graphs with missing edges.

The induced-edge double-counting identity is from @iskamag's merged R2
reduction. All finite certificates use kernel reduction.
-/

namespace Erdos128HigmanSims
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2

private def rowBlock : ℕ → Array ℕ
  | 0 => #[
    0x808500ca52948210842000012, 0x9081114a5294421084000005,
    0x121022294a52884210800000a, 0x2420445294a51084210000014,
    0x40428825294a6108420000009, 0x10a01851322a8444402000240,
    0x210220a6455508880440000a0, 0x42044148aaa25100888000140,
    0x84088215544ca011110000280, 0x851042a89914222220000120]
  | 1 => #[
    0x14030149492d0901202004800, 0x2044121692525012404001400,
    0x4088242925a4a024048002800, 0x811048524a494248090005000,
    0xa2080a4b4928480920002400, 0x806021152a951028102090000,
    0x882422a542a6040a04028000, 0x11048450a9548281408050000,
    0x2209082552a145020500a0000, 0x441010ca854a88140a0048000]
  | 2 => #[
    0xc04281649a2a082083200000, 0x104840a8b24d0304104500000,
    0x2090815145924418208a00000, 0x412102268a2c8820c11400000,
    0x8202144934515041060900000, 0x6318c62084404000018108421,
    0xc6318c4108808000030210842, 0x8c63188610090000022421084,
    0x18c6318821120000006842108, 0x318c63104224000000d084210]
  | 3 => #[
    0x1c70c310880a0000301041041, 0x30e3862110140000600182082,
    0x61871c420120400044020c104, 0xc30c3884224080000c0410608,
    0x8e18618844810000180820830, 0x34583c1101410006000814081,
    0x60f068a20282000c001020502, 0xc1a2c1c0240c0008800140a04,
    0x8b07830448104001800281028, 0x1e0d16089020800300040a050]
  | 4 => #[
    0x1b226c20282100c0000480901, 0x3606c8c050420180000809202,
    0x644d818481840110001012024, 0xc0d9130902084030000124048,
    0x89b0361204108060000240490, 0x6622330504221800000222201,
    0xc446660a08443000000444022, 0x88cccc1030806200000880444,
    0x199988a041088600001008888, 0x333111c082110c00000111110]
  | 5 => #[
    0x1420208000048884103452a92, 0x20424100000151082049a5125,
    0x408482000002a010c0924a64a, 0x81090400000502210505948b4,
    0xa101800000244420a0a29549, 0x2204240000901082048a92532,
    0x440848000028210409142ca45, 0x80508080005002181209514aa,
    0x8a1010000a00420a032a2954, 0x110212000048084140454d289]
  | 6 => #[
    0x82204200120010409105a1652, 0xc02840005002081220a4a8a5,
    0x104508000a00030240349514a, 0x208810801400041404492a694,
    0x4110210009000828089254929, 0x241102024000081221122d0b2,
    0x40601400a0001024420552545, 0x8082280140002048042aa4a8a,
    0x904408280000280885449534, 0x1208810120000501108992a49]
  | 7 => #[
    0x109044480000024420894c952, 0x2120881400000488411291685,
    0x420300a80000090086052a92a, 0x8404115000001011082a55254,
    0x8482224000020221054a24a9, 0x61108207063618284041,
    0xc221040a2c6470408482, 0x8c02181078c0e2810904,
    0x184420a0d18987021208, 0x30884141831b0c142030]
  | 8 => #[
    0xc02048842388b19080822, 0x1804090084711e30109044,
    0x1100501108c33462212088, 0x300a022118660c6424110,
    0x6010244230cc18c840601, 0x18001082808636199010450,
    0x30002104090c6c330120881, 0x220042081218c8e22241102,
    0x6000430243181c46482204, 0xc0008414063130cc80c028]
  | _ => #[
    0x300004044208cc18d8208a10, 0x6000004884119831b0411021,
    0x440000910823116322822042, 0xc00012010c223c607044084,
    0x180002022104668c4c180508, 0x600000410244191c458114202,
    0xc0000006048070388f0220424, 0x880000082808a2619a2440848,
    0x18000010501106c3306881090, 0x3000002081220d8660d00a101]

private def row (v : Fin 100) : ℕ := (rowBlock (v.val / 10))[v.val % 10]!
private def linked (v w : Fin 100) : Bool := (row v).testBit w.val

/-- Four layers of 25 vertices, with arithmetic in the two coordinates modulo five.
The six off-diagonal cases are Hafner's equations (11)–(16). -/
def coordinateRule (v w : Fin 100) : Bool :=
  let p := min v.val w.val
  let q := max v.val w.val
  let i := p/25
  let j := q/25
  let x := p/5%5
  let y := p%5
  let z := q/5%5
  let b := q%5
  let pm (lhs rhs step : ℕ) := (lhs % 5 == (rhs+step)%5) || (lhs % 5 == (rhs+5-step)%5)
  if i == j then x == z && pm y b (if i%2==0 then 1 else 2)
  else match i,j with
  | 0,1 => y == (z*x+b)%5
  | 0,2 => pm y (3*x*x+z*x+b) 1
  | 0,3 => y == ((x+5-z)^2+b)%5
  | 1,2 => y == (2*(x+5-z)^2+b)%5
  | 1,3 => pm (y+x*z) (x*x+b) 2
  | _,_ => (y+z*z)%5 == (2*x*x+3*z*x+b)%5

private def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => weight n a + (a.testBit n).toNat

private theorem weight_eq_sum (n a : ℕ) : weight n a = ∑ i : Fin n,(a.testBit i.val).toNat := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [Fin.sum_univ_castSucc,weight,ih]; rfl

private def octet (i : ℕ) : ℕ :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 / 2^(4*i)) % 16

private theorem weight_split (n k a : ℕ) :
    weight (n+k) a = weight n a + weight k (a / 2^n) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [Nat.add_succ,weight,weight,ih,Nat.testBit_div_two_pow,Nat.add_comm k n,Nat.add_assoc]

private theorem weight_mod (n a : ℕ) : weight n (a % 2^n) = weight n a := by
  rw [weight_eq_sum,weight_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Nat.testBit_mod_two_pow,i.isLt]

private def chunkWeight : ℕ → ℕ → ℕ
  | 0, a => octet (a % 16)
  | s+1, a => octet (a % 256) + chunkWeight s (a / 256)

private theorem lowByte (a : ℕ) : octet (a%256) = weight 8 a := by
  have table : ∀ j : Fin 256, octet (j.val) = weight 8 j.val := by decide +kernel
  exact (table ⟨a%256,Nat.mod_lt _ (by decide)⟩).trans (weight_mod 8 a)

private theorem lowNibble (a : ℕ) : octet (a%16) = weight 4 a := by
  have table : ∀ j : Fin 16, octet (j.val) = weight 4 j.val := by decide +kernel
  exact (table ⟨a%16,Nat.mod_lt _ (by decide)⟩).trans (weight_mod 4 a)

private theorem chunkWeight_correct (s a : ℕ) : chunkWeight s a = weight (8*s+4) a := by
  induction s generalizing a with
  | zero => exact lowNibble a
  | succ s ih =>
    rw [show 8*(s+1)+4=8+(8*s+4) by omega,weight_split,chunkWeight,lowByte,ih]
    rfl

-- Enumerate natural indices and use the kernel's closed reduction once for each certificate.
private def checkAll (p : Fin 100 → Bool) : Bool :=
  (List.range 100).all fun i => p (Fin.ofNat 100 i)

private theorem of_check {p : Fin 100 → Bool} (h : checkAll p = true) (i : Fin 100) :
    p i = true := by
  have hmem : i.val ∈ List.range 100 := List.mem_range.mpr i.isLt
  have hh := List.all_eq_true.mp h i.val hmem
  simpa [Fin.ofNat,Nat.mod_eq_of_lt i.isLt] using hh

private def testPair (v w : Fin 100) : Bool :=
  (linked v w == coordinateRule v w) &&
  (linked v w == linked w v) &&
  (chunkWeight 12 (row v &&& row w) ==
    (if v = w then 22 else if linked v w then 0 else 6))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem row_check (v : Fin 100) : checkAll (testPair v) = true := by
  fin_cases v <;> decide +kernel

private theorem tested (v w : Fin 100) : testPair v w = true := of_check (row_check v) w

theorem rows_agree (v w : Fin 100) : linked v w = coordinateRule v w := by
  have h := tested v w
  exact beq_iff_eq.mp ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).1)).1)

private theorem rows_symm (v w : Fin 100) : linked v w = linked w v := by
  have h := tested v w
  exact beq_iff_eq.mp ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).1)).2)

private theorem row_intersections (v w : Fin 100) :
    weight 100 (row v &&& row w) = if v=w then 22 else if linked v w then 0 else 6 := by
  rw [← show chunkWeight 12 (row v &&& row w) = weight 100 _ from chunkWeight_correct ..]
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (tested v w)).2

private theorem rows_loopless : ∀ v : Fin 100, linked v v = false := by decide +kernel

private theorem row_degree (v : Fin 100) : weight 100 (row v) = 22 := by
  rw [← show chunkWeight 12 (row v) = weight 100 _ from chunkWeight_correct ..]
  exact beq_iff_eq.mp (of_check (p := fun i => chunkWeight 12 (row i) == 22) (by decide +kernel) v)

private theorem first_half_mask (v : Fin 100) :
    weight 100 (row v &&& (2^50-1)) = if v.val < 50 then 7 else 15 := by
  rw [← show chunkWeight 12 (row v &&& (2^50-1)) = weight 100 _ from chunkWeight_correct ..]
  exact beq_iff_eq.mp (of_check (p := fun i => chunkWeight 12 (row i &&& (2^50-1)) ==
    (if i.val < 50 then 7 else 15)) (by decide +kernel) v)
private def support (a : ℕ) : Finset (Fin 100) := Finset.univ.filter fun i => a.testBit i.val

private theorem card_support (a : ℕ) : #(support a) = weight 100 a := by
  rw [support,Finset.card_filter,weight_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases a.testBit i.val <;> rfl

/-- Hafner's four-layer coordinate graph. The lookup table is certified against
the coordinate equations by rows_agree. -/
def graph : SimpleGraph (Fin 100) where
  Adj v w := linked v w = true
  symm := ⟨fun v w h => (rows_symm v w).symm.trans h⟩
  loopless := ⟨fun v => by change linked v v ≠ true; rw [rows_loopless]; decide⟩

instance : DecidableRel graph.Adj := fun v w => inferInstanceAs (Decidable (linked v w=true))

theorem adj_iff_coordinateRule (v w : Fin 100) : graph.Adj v w ↔ coordinateRule v w = true := by
  change linked v w=true ↔ _
  rw [rows_agree]

private theorem common_card (v w : Fin 100) :
    Fintype.card (graph.commonNeighbors v w) = weight 100 (row v &&& row w) := by
  classical
  rw [← card_support, ← Set.toFinset_card]
  congr 1
  ext u
  rw [Set.mem_toFinset,SimpleGraph.mem_commonNeighbors]
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Nat.testBit_and,Bool.and_eq_true_iff]
  rfl

theorem parameters : graph.IsSRGWith 100 22 0 6 := by
  classical
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v
    have he : graph.neighborFinset v = support (row v) := by
      ext u
      rw [graph.mem_neighborFinset]
      simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    rw [← graph.card_neighborFinset_eq_degree,he,card_support,row_degree]
  · intro v w hvw
    have hne := graph.ne_of_adj hvw
    change linked v w = true at hvw
    rw [common_card,row_intersections,if_neg hne,if_pos hvw]
  · intro v w hne hvw
    change ¬ linked v w=true at hvw
    rw [common_card,row_intersections,if_neg hne,if_neg hvw]

theorem coordinate_half :
    ∃ S : Finset (Fin 100), #S=50 ∧ (graph.induce (↑S : Set (Fin 100))).edgeSet.ncard = 175 := by
  let S := support (2^50-1)
  have hcard : #S=50 := by change #(support _) = _; rw [card_support]; decide
  have hdeg (v : Fin 100) (hv : v ∈ S) : #(S.filter (graph.Adj v)) = 7 := by
    have heq : S.filter (graph.Adj v) = support (row v &&& (2^50-1)) := by
      ext w
      simp [S,support,graph,linked,Nat.testBit_and,and_comm]
    have hlt : v.val<50 := by
      change v ∈ Finset.univ.filter _ at hv
      have hb := (Finset.mem_filter.mp hv).2
      change (2^50-1 : ℕ).testBit v.val = true at hb
      simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hb
    rw [heq,card_support,first_half_mask,if_pos hlt]
  have he := two_mul_induce_edgeSet_ncard graph S
  rw [Finset.sum_congr rfl hdeg] at he
  simp [hcard] at he
  exact ⟨S,hcard,by omega⟩
open Matrix

/-- A quadratic lower bound for every real vector on a graph with the Higman–Sims
parameters. The proof factors the difference as a squared norm. -/
theorem quadratic_lower {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsSRGWith 100 22 0 6) (x : V → ℝ) :
    3*(∑ v, x v)^2 ≤ 10*(x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) + 80*(x ⬝ᵥ x) := by
  classical
  let A := G.adjMatrix ℝ
  let I : Matrix V V ℝ := 1
  let J : Matrix V V ℝ := fun _ _ => 1
  let C := (10:ℝ) • A + (80:ℝ) • I - (3:ℝ) • J
  have hcompl : Gᶜ.adjMatrix ℝ = J-I-A := by
    ext i j
    change Gᶜ.adjMatrix ℝ i j = (1-(1 : Matrix V V ℝ) i j)-G.adjMatrix ℝ i j
    by_cases hij : i = j
    · subst j; simp
    · by_cases ha : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj,hij,ha]
  have hAA : A*A=(16:ℝ) • I-(6:ℝ) • A+(6:ℝ) • J := by
    have hh := h.matrix_eq (α := ℝ)
    simp only [pow_two,zero_smul,add_zero,hcompl] at hh
    change A*A=22 • I+6 • (J-I-A) at hh
    rw [hh]
    ext i j
    change 22 • I i j + 6 • (J i j-I i j-A i j) = 16*I i j-6*A i j+6*J i j
    simp only [nsmul_eq_mul]; ring
  have hAJ : A*J=(22:ℝ) • J := by
    ext i j
    change (G.adjMatrix ℝ * J) i j = 22*1
    rw [G.adjMatrix_mul_apply]
    change (∑ _ ∈ G.neighborFinset i,(1:ℝ)) = _
    simp [h.regular i]
  have hJA : J*A=(22:ℝ) • J := by
    ext i j
    change (J*G.adjMatrix ℝ) i j = 22*1
    rw [G.mul_adjMatrix_apply]
    change (∑ _ ∈ G.neighborFinset j,(1:ℝ)) = _
    simp [h.regular j]
  have hJJ : J*J=(100:ℝ) • J := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _ : V,(1:ℝ)*1) = 100*1
    simp [h.card]
  have hCC : C*C=(100:ℝ) • C := by
    dsimp only [C]
    simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hAA,hAJ,hJA,hJJ,
      show A*I=A from mul_one _,show I*A=A from one_mul _,show I*J=J from one_mul _,
      show J*I=J from mul_one _,show I*I=I from one_mul _]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hsym : C.transpose = C := by
    dsimp only [C]
    rw [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_smul]
    change (10:ℝ) • (G.adjMatrix ℝ).transpose + (80:ℝ) • (1 : Matrix V V ℝ).transpose - (3:ℝ) • J = _
    rw [G.transpose_adjMatrix,Matrix.transpose_one]
  have hpos : 0 ≤ (C *ᵥ x) ⬝ᵥ (C *ᵥ x) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsq : (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = 100*(x ⬝ᵥ (C *ᵥ x)) := by
    calc
      _ = (C.transpose *ᵥ x) ⬝ᵥ (C *ᵥ x) := by rw [hsym]
      _ = x ⬝ᵥ (C *ᵥ (C *ᵥ x)) := by
        rw [dotProduct_comm (C.transpose *ᵥ x) (C *ᵥ x)]
        exact Matrix.dotProduct_transpose_mulVec C (C *ᵥ x) x
      _ = _ := by rw [Matrix.mulVec_mulVec,hCC,Matrix.smul_mulVec,dotProduct_smul]; rfl
  have hsum : x ⬝ᵥ (J *ᵥ x) = (∑ v,x v)^2 := by
    have he : J *ᵥ x = fun _ => ∑ v,x v := by
      ext i; simp [J,Matrix.mulVec,dotProduct]
    rw [he,pow_two]
    simp [dotProduct,Finset.sum_mul]
  rw [hsq] at hpos
  dsimp only [C] at hpos
  rw [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    show I *ᵥ x = x from Matrix.one_mulVec _,dotProduct_sub,dotProduct_add,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,hsum] at hpos
  change 0 ≤ 100*(10*(x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x))+80*(x ⬝ᵥ x)-3*(∑ v,x v)^2) at hpos
  linarith only [hpos]

/-- Fractional halves have at least 175 weighted edges. The quadratic form counts each edge twice. -/
theorem weighted_half_lower {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsSRGWith 100 22 0 6) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hs : ∑ v,x v = 50) : 350 ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  have hh := quadratic_lower G h x
  have hnorm : x ⬝ᵥ x ≤ ∑ v,x v :=
    Finset.sum_le_sum fun v _ => by nlinarith only [mul_nonneg (hx v).1 (sub_nonneg.mpr (hx v).2)]
  rw [hs] at hh hnorm
  linarith only [hh,hnorm]

theorem half_edges_lower {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsSRGWith 100 22 0 6) (S : Finset V) (hs : #S=50) :
    175 ≤ (G.induce (↑S : Set V)).edgeSet.ncard := by
  classical
  let x : V → ℝ := fun v => if v ∈ S then 1 else 0
  have hmass : ∑ v,x v=50 := by simp [x,hs]
  have hh := weighted_half_lower G h x (fun v => by dsimp [x]; split <;> norm_num) hmass
  have hsum : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ v ∈ S, (#(S.filter (G.Adj v)):ℝ) := by
    simp only [dotProduct,x,SimpleGraph.adjMatrix_mulVec_apply,ite_mul,one_mul,zero_mul,
      ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro v hv
    have hid : G.neighborFinset v ∩ S = S.filter (G.Adj v) := by ext w; simp [and_comm]
    simp [hid]
  have he := two_mul_induce_edgeSet_ncard G S
  rw [hsum] at hh
  have hh' : 350 ≤ ∑ v ∈ S,#(S.filter (G.Adj v)) := by exact_mod_cast hh
  omega

/-- Pull a sparse half back along a graph homomorphism. Each target color class
has internal maximum degree at most k and each fiber has at most b vertices. -/
theorem sparse_half_of_bounded_fibers {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq W] (F : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : F →g H) (color : W → Bool) (k b : ℕ)
    (hdeg : ∀ w, #((H.neighborFinset w).filter (fun u => color u = color w)) ≤ k)
    (hfib : ∀ w, #(Finset.univ.filter (fun v : V => f v = w)) ≤ b)
    (hsize : 25 * k * b ≤ 2 * Fintype.card V) :
    ∃ S : Finset V, #S = Fintype.card V / 2 ∧
      50 * (F.induce (↑S : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  let n := Fintype.card V
  let T := Finset.univ.filter (fun v : V => color (f v) = true)
  have hside : ∃ c : Bool, n / 2 ≤ #(Finset.univ.filter (fun v : V => color (f v) = c)) := by
    by_cases h : n / 2 ≤ #T
    · exact ⟨true,h⟩
    · refine ⟨false,?_⟩
      have he : Finset.univ.filter (fun v : V => color (f v) = false) = Tᶜ := by
        ext v
        simp [T]
      rw [he,Finset.card_compl]
      change n/2 ≤ n - #T
      omega
  obtain ⟨c,hc⟩ := hside
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hc
  have hcolor (v : V) (hv : v ∈ S) : color (f v) = c := (Finset.mem_filter.mp (hS hv)).2
  have hloc (v : V) (hv : v ∈ S) : #(S.filter (F.Adj v)) ≤ b*k := by
    let U := (H.neighborFinset (f v)).filter (fun u => color u = color (f v))
    have hm (u : V) (hu : u ∈ S.filter (F.Adj v)) : f u ∈ U := by
      obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr (f.map_adj ha),
        (hcolor u hs).trans (hcolor v hv).symm⟩
    refine (Finset.card_le_mul_card_image_of_maps_to hm b (fun w _ => ?_)).trans
      (Nat.mul_le_mul_left b (hdeg (f v)))
    refine (Finset.card_le_card ?_).trans (hfib w)
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2⟩
  have he := two_mul_induce_edgeSet_ncard F S
  have hsum := Finset.sum_le_sum hloc
  simp only [Finset.sum_const,smul_eq_mul,hcard,← he] at hsum
  have hsmall : 2*(n/2) ≤ n := by omega
  have hprod := Nat.mul_le_mul hsmall hsize
  refine ⟨S,hcard,?_⟩
  change 50 * (F.induce (↑S : Set V)).edgeSet.ncard ≤ n^2
  change 2 * (n/2) * (25*k*b) ≤ n * (2*n) at hprod
  nlinarith only [hsum,hprod]

/-- In Hafner's coordinates the first two layers attain the half-set lower bound. -/
theorem exact_minimum : IsLeast
    {m : ℕ | ∃ S : Finset (Fin 100), #S = 50 ∧
      (graph.induce (↑S : Set (Fin 100))).edgeSet.ncard = m} 175 := by
  refine ⟨coordinate_half,?_⟩
  rintro m ⟨S,hs,rfl⟩
  exact half_edges_lower graph parameters S hs

private def layerColor (v : Fin 100) : Bool := decide (v.val < 50)

private theorem first_neighbors (v : Fin 100) :
    #((graph.neighborFinset v).filter (fun u => layerColor u = true)) =
      if v.val < 50 then 7 else 15 := by
  have he : (graph.neighborFinset v).filter (fun u => layerColor u = true) =
      support (row v &&& (2^50-1)) := by
    ext u
    rw [Finset.mem_filter,graph.mem_neighborFinset]
    simp only [Finset.mem_filter,support,Finset.mem_univ,
      true_and,Nat.testBit_and,Bool.and_eq_true_iff,Nat.testBit_two_pow_sub_one,layerColor]
    rfl
  rw [he,card_support,first_half_mask]

private theorem same_color_degree (v : Fin 100) :
    #((graph.neighborFinset v).filter (fun u => layerColor u = layerColor v)) ≤ 7 := by
  have hc := first_neighbors v
  by_cases h : v.val < 50
  · rw [show layerColor v = true by simp [layerColor,h]]
    rw [if_pos h] at hc
    omega
  · rw [show layerColor v = false by simp [layerColor,h]]
    rw [if_neg h] at hc
    have hh := Finset.card_filter_add_card_filter_not (s := graph.neighborFinset v)
      (fun u => layerColor u = true)
    simp only [Bool.not_eq_true] at hh
    rw [graph.card_neighborFinset_eq_degree,parameters.regular v] at hh
    omega

/-- The sparse-half bound for graphs mapping to Higman–Sims with largest
fiber at most 2n/175, including nonuniform blowups and their spanning subgraphs. -/
theorem sparse_half_of_higman_sims_hom {V : Type} [Fintype V] (F : SimpleGraph V)
    (f : F →g graph) (b : ℕ)
    (hfib : ∀ w, #(Finset.univ.filter (fun v : V => f v = w)) ≤ b)
    (hsize : 175*b ≤ 2 * Fintype.card V) :
    ∃ S : Finset V, #S = Fintype.card V / 2 ∧
      50 * (F.induce (↑S : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 :=
  sparse_half_of_bounded_fibers F graph f layerColor 7 b same_color_degree hfib hsize

end Erdos128HigmanSims
#print axioms Erdos128HigmanSims.adj_iff_coordinateRule
#print axioms Erdos128HigmanSims.parameters
#print axioms Erdos128HigmanSims.exact_minimum
#print axioms Erdos128HigmanSims.weighted_half_lower
#print axioms Erdos128HigmanSims.sparse_half_of_higman_sims_hom
