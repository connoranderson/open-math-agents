import Mathlib

/-!
# Seven-point rank-four cuts in the three-term progression problem

An independent set contains no genuine three-term progression.
Two disjoint triples joined across a matching by three triples through a
seventh point force independent sets to have at most four vertices. This
file checks the resulting inequalities for every geometric realization of
eighteen ordered charts and for forty-one oriented exceptional shapes.

For the family (0,1,2,t,2t-2,2t-1,2t) with t ≥ 5, the rank inequality
defines a facet on the seven coordinates. The vector assigning 3/5 to each
of the seven positions separates the inequality from interval rank bounds.
The file also proves a general criterion for extending rank facets to all
coordinates. The final theorem recovers one of the ordered charts or one
of the exceptional shapes from any of 122 explicit midpoint templates.
The companion enumeration verifies completeness by rational elimination.

The finite support plan follows the five-position cuts in note 178452.
The separate classification at eight and nine positions is due to
@siddsg7, note 180047. These results concern the finite problem and
leave the asymptotic formula for r3 open.
-/

namespace Rank142.Seven

/-- Indices of triples, in increasing lexicographic order. -/
def triples : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6),
    (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 3, 4),
    (0, 3, 5), (0, 3, 6), (0, 4, 5), (0, 4, 6), (0, 5, 6),
    (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 4),
    (1, 3, 5), (1, 3, 6), (1, 4, 5), (1, 4, 6), (1, 5, 6),
    (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 4, 5), (2, 4, 6),
    (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)]

def triple (i : Fin 35) : Fin 7 × Fin 7 × Fin 7 :=
  triples.get ⟨i.val, by change i.val < 35; exact i.isLt⟩

abbrev edge (x : Fin 7 → ℝ) (i : Fin 35) : Prop :=
  x (triple i).1 + x (triple i).2.2 = 2 * x (triple i).2.1

noncomputable def actualMask (x : Fin 7 → ℝ) : BitVec 35 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 35 => decide (edge x i)))).cast (by simp)

theorem actualMask_bit (x : Fin 7 → ℝ) (i : Fin 35) :
    (actualMask x).getLsbD i.val = decide (edge x i) := by
  simp only [actualMask, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

theorem actualMask_bit_iff (x : Fin 7 → ℝ) (i : Fin 35) :
    (actualMask x).getLsbD i.val = true ↔ edge x i := by
  rw [actualMask_bit, decide_eq_true_eq]

theorem mask_ext {a b : BitVec 35} (h : ∀ i : Fin 35, a.getLsbD i.val = b.getLsbD i.val) :
    a = b :=
  BitVec.eq_of_getLsbD_eq (fun i hi => h ⟨i, hi⟩)

theorem submask_iff {u v : BitVec 35} :
    u &&& v = u ↔ ∀ i : Fin 35, u.getLsbD i.val = true → v.getLsbD i.val = true := by
  constructor
  · intro h i hi
    have e := congrArg (fun w : BitVec 35 => w.getLsbD i.val) h
    simpa [hi] using e
  · intro h
    apply mask_ext
    intro i
    rw [BitVec.getLsbD_and]
    cases e : u.getLsbD i.val with
    | false => rfl
    | true => rw [h i e]; rfl

theorem edge_of_bit {x : Fin 7 → ℝ} {t : BitVec 35}
    (hs : t &&& actualMask x = t) (i : Fin 35) (h : t.getLsbD i.val = true) : edge x i :=
  (actualMask_bit_iff x i).mp ((submask_iff.mp hs) i h)

theorem triple_ordered : ∀ i : Fin 35,
    (triple i).1 < (triple i).2.1 ∧ (triple i).2.1 < (triple i).2.2 := by decide +kernel

theorem triple_complete : ∀ a b c : Fin 7, a < b → b < c → ∃ i : Fin 35, triple i = (a,b,c) := by
  decide +kernel

def templates : List (BitVec 35) :=
  [34676865, 34684930, 37797892, 41976897, 41977986, 42993792, 50332738,
    50339970, 51421312, 75499650, 269008960, 269525120, 269551624, 269557889,
    276857921, 277874689, 277940352, 285280264, 286328832, 303046785, 310412289,
    318900228, 1074270274, 1074274370, 1074275329, 1074831424, 1074831488, 1074864257,
    1108346884, 1108353025, 1111558152, 1343266816, 1343293444, 1343299585, 2148598020,
    2155905288, 2155907200, 2156003586, 2156921092, 2156923010, 2156986624, 2164294722,
    2164301952, 2164786242, 2164819008, 2189459586, 2190475394, 2190475528, 2190508160,
    2222983297, 2231410689, 2685403396, 2751528976, 2753593352, 3221260292, 3222315009,
    3229616129, 3254788162, 3254910992, 3255861252, 3263234050, 8590008450, 8594169984,
    8594653249, 8598358146, 8598847553, 8598849664, 8599371841, 8599373954, 8599406720,
    8631877762, 8631877896, 8632959104, 8859459585, 8866758914, 8891957380, 8892973072,
    9160392964, 9162457096, 9193914628, 9194176516, 9196044296, 10745806913, 10745809026,
    10779363456, 10779394176, 11276419080, 17179904132, 17179911169, 17180952641, 17180985472,
    17188817024, 17189306401, 17189308545, 17214472452, 17214474241, 17222860929, 17222926592,
    17249075460, 17449419012, 17449420801, 17457742084, 17457807616, 17491296512, 17716772994,
    17717788802, 17717790785, 17783849090, 17783980034, 19327387649, 19327910152, 19328434436,
    19328467202, 19329450017, 19329450241, 19363070080, 19865274369, 19866386560, 19899875456,
    21474870273, 21475885089, 21475885185]

end Rank142.Seven

/- Rank-four cuts, their fractional separation, and a seven-point family. -/

namespace Rank142
open Finset

/-- The three points form an arithmetic progression in some order. -/
def apEdge (a b c : ℕ) : Prop := a+c=b+b ∨ a+b=c+c ∨ b+c=a+a

private theorem mask_cut : ∀ U : Finset (Fin 7),
    (¬ (0∈U ∧ 1∈U ∧ 2∈U)) → (¬ (4∈U ∧ 5∈U ∧ 6∈U)) →
    (¬ (3∈U ∧ 0∈U ∧ 6∈U)) → (¬ (3∈U ∧ 1∈U ∧ 5∈U)) →
    (¬ (3∈U ∧ 2∈U ∧ 4∈U)) → U.card ≤ 4 := by decide +kernel

/-- Two disjoint progression triples are matched by three further triples
through a common seventh vertex. This works for any choices of midpoint. -/
theorem seven_matched_cut (x : Fin 7 → ℕ) (hx : Function.Injective x)
    (w₁ : apEdge (x 0) (x 1) (x 2)) (w₂ : apEdge (x 4) (x 5) (x 6))
    (e₁ : apEdge (x 3) (x 0) (x 6)) (e₂ : apEdge (x 3) (x 1) (x 5))
    (e₃ : apEdge (x 3) (x 2) (x 4)) (A : Finset ℕ) (hA : ThreeAPFree (A : Set ℕ)) :
    (A ∩ univ.image x).card ≤ 4 := by
  classical
  let U := univ.filter fun i => x i∈A
  have edge (i j k : Fin 7) (ij : i≠j) (ik : i≠k) (ji : j≠i)
      (h : apEdge (x i) (x j) (x k)) : ¬ (i∈U ∧ j∈U ∧ k∈U) := by
    rintro ⟨hi,hj,hk⟩
    obtain hi := (mem_filter.mp hi).2
    obtain hj := (mem_filter.mp hj).2
    obtain hk := (mem_filter.mp hk).2
    obtain eq|eq|eq := h
    · exact ij (hx (hA hi hj hk eq))
    · exact ik (hx (hA hi hk hj eq))
    · exact ji (hx (hA hj hi hk eq))
  have eq : A ∩ univ.image x = U.image x := by
    ext z
    simp [U]
    constructor
    · rintro ⟨ha,i,rfl⟩
      exact ⟨i,ha,rfl⟩
    · rintro ⟨i,ha,rfl⟩
      exact ⟨ha,i,rfl⟩
  rw [eq]
  exact (card_image_le).trans (mask_cut U
    (edge _ _ _ (by decide) (by decide) (by decide) w₁)
    (edge _ _ _ (by decide) (by decide) (by decide) w₂)
    (edge _ _ _ (by decide) (by decide) (by decide) e₁)
    (edge _ _ _ (by decide) (by decide) (by decide) e₂)
    (edge _ _ _ (by decide) (by decide) (by decide) e₃))

/-- In units of one fifth, the witness puts mass three on each selected point.
It satisfies all three- and five-position cuts and all competing rank-four
cuts whose support omits any one of the seven points. -/
theorem fractional_separation (S : Finset ℕ) (hs : S.card=7) :
    5*4 < 3*S.card ∧
    (∀ T : Finset ℕ, T.card≤3 → 3*(S∩T).card≤5*2) ∧
    (∀ T : Finset ℕ, T.card≤5 → 3*(S∩T).card≤5*3) ∧
    (∀ T : Finset ℕ, ¬ S⊆T → 3*(S∩T).card≤5*4) ∧
    (∀ T : Finset ℕ, 3*(S∩T).card≤5*5) := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro T ht; have := card_le_card (inter_subset_right (s₁:=S) (s₂:=T)); omega
  · intro T ht; have := card_le_card (inter_subset_right (s₁:=S) (s₂:=T)); omega
  · intro T ht
    have hlt : (S∩T).card < S.card := by
      by_contra! he
      have h := Finset.eq_of_subset_of_card_le (inter_subset_left (s₁:=S) (s₂:=T)) he
      exact ht ((Finset.inter_eq_left.mp h))
    omega
  · intro T; have := card_le_card (inter_subset_left (s₁:=S) (s₂:=T)); omega

/-- An infinite, affinely inequivalent family. The two wings have spacing one. -/
def family (t : ℕ) : Fin 7 → ℕ := ![0,1,2,t,2*t-2,2*t-1,2*t]

theorem family_inj (t : ℕ) (ht : 5≤t) : Function.Injective (family t) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [family] at * <;> omega

theorem family_cut (t : ℕ) (ht : 5≤t) (A : Finset ℕ) (hA : ThreeAPFree (A : Set ℕ)) :
    (A ∩ univ.image (family t)).card ≤ 4 := by
  apply seven_matched_cut (family t) (family_inj t ht) <;> try assumption
  all_goals simp [apEdge,family] <;> omega

/-- These seven-point cuts survive even in the presence of all eight-term
progression cuts: no eight-term progression contains the chosen seven. -/
theorem family_outside_eight (t o d : ℕ) (ht : 5≤t) :
    ¬ univ.image (family t) ⊆ (range 8).image (fun i => o+i*d) := by
  intro h
  have mem (j : Fin 7) : ∃ i<8, o+i*d=family t j := by
    simpa using h (mem_image.mpr ⟨j, mem_univ _,rfl⟩)
  obtain ⟨a,_,ha⟩ := mem 0
  obtain ⟨b,_,hb⟩ := mem 1
  obtain ⟨c,hc,he⟩ := mem 6
  simp [family] at ha hb he
  have ho : o=0 := by omega
  simp [ho] at hb he
  have hd : d=1 := hb.2
  simp [hd] at he
  omega

end Rank142

/- Certificates for the isolated seven-point patterns. -/

namespace Rank142
open Finset

/-- Pattern order matches the forty-one oriented isolated rays in the classification. -/
def isolatedRays : List (Fin 7 → ℕ) :=
  [![0,6,8,10,11,12,14],
   ![0,9,12,13,14,15,18],
   ![0,9,13,15,17,18,21],
   ![0,9,11,12,13,15,18],
   ![0,2,4,5,7,8,9],
   ![0,2,4,5,6,7,8],
   ![0,2,3,4,5,6,7],
   ![0,4,7,8,10,12,14],
   ![0,6,8,10,12,13,16],
   ![0,1,3,4,5,6,7],
   ![0,1,2,4,5,6,7],
   ![0,1,2,3,5,6,7],
   ![0,1,2,3,4,6,7],
   ![0,3,5,6,7,8,11],
   ![0,3,4,5,6,8,11],
   ![0,6,8,9,10,12,18],
   ![0,9,15,17,18,19,21],
   ![0,9,15,18,19,21,23],
   ![0,9,12,14,15,16,18],
   ![0,6,9,10,12,14,18],
   ![0,1,2,4,5,7,9],
   ![0,1,2,3,4,6,8],
   ![0,1,2,3,4,5,7],
   ![0,2,4,6,7,10,14],
   ![0,3,4,6,8,10,16],
   ![0,8,10,11,12,16,22],
   ![0,8,9,12,16,18,24],
   ![0,4,6,8,9,12,18],
   ![0,2,3,4,6,8,14],
   ![0,3,5,6,7,9,18],
   ![0,3,4,6,8,12,21],
   ![0,3,4,5,6,9,18],
   ![0,9,12,16,18,20,24],
   ![0,9,12,18,20,24,28],
   ![0,6,10,11,12,14,22],
   ![0,6,8,12,15,16,24],
   ![0,4,8,10,16,19,28],
   ![0,4,6,8,12,15,24],
   ![0,2,4,5,8,14,23],
   ![0,2,3,4,6,12,21],
   ![0,2,3,4,6,9,18]]

/-- A five-point incidence certificate suffices for any midpoint-preserving copy. -/
theorem modeled_cut {p x : Fin 7 → ℕ} (hx : Function.Injective x)
    (hm : ∀ i j k, p i + p k = p j + p j → x i + x k = x j + x j)
    (cover : ∀ U ∈ (univ : Finset (Fin 7)).powersetCard 5,
      ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i≠j ∧ p i + p k = p j + p j)
    (A : Finset ℕ) (hA : ThreeAPFree (A : Set ℕ)) :
    (A ∩ univ.image x).card ≤ 4 := by
  classical
  let U := univ.filter fun i => x i∈A
  have eq : A ∩ univ.image x = U.image x := by
    ext z
    simp [U]
    constructor
    · rintro ⟨ha,i,rfl⟩
      exact ⟨i,ha,rfl⟩
    · rintro ⟨i,ha,rfl⟩
      exact ⟨ha,i,rfl⟩
  rw [eq]
  apply card_image_le.trans
  by_contra! h
  obtain ⟨V,hV,hc⟩ := exists_subset_card_eq (show 5≤U.card by omega)
  obtain ⟨i,hi,j,hj,k,hk,hne,he⟩ := cover V (mem_powersetCard.mpr ⟨subset_univ _,hc⟩)
  exact hne (hx (hA (mem_filter.mp (hV hi)).2 (mem_filter.mp (hV hj)).2
    (mem_filter.mp (hV hk)).2 (hm i j k he)))

private theorem all_isolated_hit : ∀ p ∈ isolatedRays,
    ∀ U ∈ (univ : Finset (Fin 7)).powersetCard 5,
      ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i≠j ∧ p i + p k = p j + p j := by
  decide +kernel

theorem isolated_cut {p x : Fin 7 → ℕ} (hp : p∈isolatedRays) (hx : Function.Injective x)
    (hm : ∀ i j k, p i + p k = p j + p j → x i + x k = x j + x j)
    (A : Finset ℕ) (hA : ThreeAPFree (A : Set ℕ)) : (A ∩ univ.image x).card ≤ 4 :=
  modeled_cut hx hm (all_isolated_hit p hp) A hA

end Rank142

/- Facet certificate for the seven-point family. -/

namespace Rank142
open Finset

set_option maxHeartbeats 3000000 in
theorem family_chamber {t : ℕ} (ht : 5≤t) (i j k : Fin 7) :
    family t i + family t k = family t j + family t j →
      family 5 i + family 5 k = family 5 j + family 5 j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [family] <;> omega

/-- The only linear form constant on all genuine four-point maximizers is a
multiple of their cardinality. Thus the rank-four inequality defines a facet
of the seven-coordinate independence polytope for every parameter t≥5. -/
theorem family_facet {t : ℕ} (ht : 5≤t) (w : Fin 7 → ℚ) (c : ℚ)
    (tight : ∀ U : Finset (Fin 7), U.card=4 →
      ThreeAPFree (↑(U.image (family t)) : Set ℕ) → ∑ i∈U, w i = c) :
    ∀ i, w i = w 0 := by
  have free (U : Finset (Fin 7))
      (h : ∀ i∈U, ∀ j∈U, ∀ k∈U, family 5 i + family 5 k = family 5 j + family 5 j → i=j) :
      ThreeAPFree (↑(U.image (family t)) : Set ℕ) := by
    intro a ha b hb z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact congrArg _ (h i hi j hj k hk (family_chamber ht i j k he))
  have h0 := tight {0,1,4,5} (by decide) (free _ (by decide +kernel))
  have h1 := tight {0,1,4,6} (by decide) (free _ (by decide +kernel))
  have h2 := tight {0,1,5,6} (by decide) (free _ (by decide +kernel))
  have h3 := tight {0,2,3,5} (by decide) (free _ (by decide +kernel))
  have h4 := tight {0,2,4,5} (by decide) (free _ (by decide +kernel))
  have h5 := tight {0,3,4,5} (by decide) (free _ (by decide +kernel))
  have h6 := tight {1,2,4,5} (by decide) (free _ (by decide +kernel))
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at h0 h1 h2 h3 h4 h5 h6
  intro i
  fin_cases i
  · rfl
  · change w 1 = w 0
    linarith only [h0, h1, h2, h3, h4, h5, h6]
  · change w 2 = w 0
    linarith only [h0, h1, h2, h3, h4, h5, h6]
  · change w 3 = w 0
    linarith only [h0, h1, h2, h3, h4, h5, h6]
  · change w 4 = w 0
    linarith only [h0, h1, h2, h3, h4, h5, h6]
  · change w 5 = w 0
    linarith only [h0, h1, h2, h3, h4, h5, h6]
  · change w 6 = w 0
    linarith only [h0, h1, h2, h3, h4, h5, h6]

end Rank142

/- Separation from all integer interval rank inequalities. -/

namespace Rank142
open Finset

/-- On each interval the displayed mass is at most the cardinality of an
explicit progression-free subset, in units of one fifth. Thus all interval
rank inequalities accept the fractional witness. -/
theorem interval_separation (S : Finset ℕ) (hs : S.card = 7)
    (hspan : ∀ a, ¬ S ⊆ Icc a (a+7)) (a n : ℕ) :
    ∃ W : Finset ℕ, W ⊆ Icc a (a+n) ∧ ThreeAPFree (W : Set ℕ) ∧
      3*(S ∩ Icc a (a+n)).card ≤ 5*W.card := by
  let I := Icc a (a+n)
  have hsize : (S∩I).card ≤ n+1 := by
    have := card_le_card (inter_subset_right (s₁:=S) (s₂:=I))
    have e : I.card=n+1 := by simp only [I,Nat.card_Icc]; omega
    rwa [e] at this
  have small (hn : n<8) : (S∩I).card ≤ 6 := by
    have hproper : ¬ S ⊆ I := fun hh => hspan a
      (hh.trans (Finset.Icc_subset_Icc_right (by omega)))
    have := (fractional_separation S hs).2.2.2.1 I hproper
    omega
  have lift (J : Finset ℕ) (hj : ∀ k∈J, k≤n) (hf : ThreeAPFree (J : Set ℕ))
      (mass : 3*(S∩I).card ≤ 5*J.card) :
      ∃ W : Finset ℕ, W ⊆ I ∧ ThreeAPFree (W : Set ℕ) ∧ 3*(S∩I).card ≤ 5*W.card := by
    refine ⟨J.image (fun x => a+x), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j,jh,rfl⟩ := mem_image.mp hx
      have := hj j jh
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro x hx y hy z hz eq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      exact congrArg (a+·) (hf hi hj hk (by omega))
    · rwa [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  change ∃ W : Finset ℕ, W ⊆ I ∧ ThreeAPFree (W : Set ℕ) ∧ 3*(S ∩ I).card ≤ 5*W.card
  by_cases h8 : 8≤n
  · apply lift {0,1,3,7,8} _ (by decide)
    · have hh := (fractional_separation S hs).2.2.2.2 I
      exact hh
    · intro k hk
      simp at hk
      omega
  have h6 := small (by omega)
  by_cases h4 : 4≤n
  · apply lift {0,1,3,4} _ (by decide)
    · change 3*(S∩I).card ≤ 5*4
      omega
    · intro k hk
      simp at hk
      omega
  by_cases h3 : 3≤n
  · apply lift {0,1,3} _ (by decide)
    · change 3*(S∩I).card ≤ 5*3
      omega
    · intro k hk
      simp at hk
      omega
  by_cases h1 : 1≤n
  · apply lift {0,1} _ (by decide)
    · change 3*(S∩I).card ≤ 5*2
      omega
    · intro k hk
      simp at hk
      omega
  apply lift {0} _ (by decide)
  · change 3*(S∩I).card ≤ 5*1
    omega
  · simp

end Rank142

/- Lifting a rank facet from its support to all ground coordinates. -/

namespace Rank142
open Finset

/-- If adjoining any exterior vertex increases the rank, every linear form
constant on the tight face has zero coefficient at every exterior vertex. -/
theorem zero_lift {V S : Finset ℕ} (hSV : S⊆V) (r : ℕ)
    (cut : ∀ T⊆S, ThreeAPFree (T : Set ℕ) → T.card ≤ r)
    (extend : ∀ v∈V, v∉S → ∃ T⊆insert v S, ThreeAPFree (T : Set ℕ) ∧ T.card=r+1)
    (w : ℕ→ℚ) (c : ℚ)
    (tight : ∀ T⊆V, ThreeAPFree (T : Set ℕ) → (T∩S).card=r → ∑ x∈T, w x=c) :
    ∀ v∈V, v∉S → w v=0 := by
  intro v hv hout
  obtain ⟨T,hsub,hf,hc⟩ := extend v hv hout
  have hvT : v∈T := by
    by_contra h
    have hh : T⊆S := by
      intro x hx
      rcases mem_insert.mp (hsub hx) with e|inside
      · subst x; contradiction
      · exact inside
    have := cut T hh hf
    omega
  have he : T.erase v = T∩S := by
    ext x
    simp only [mem_erase,mem_inter]
    constructor
    · rintro ⟨hne,hx⟩
      exact ⟨hx,(mem_insert.mp (hsub hx)).resolve_left hne⟩
    · rintro ⟨ht,hs⟩
      exact ⟨fun e => hout (e ▸ hs),ht⟩
  have hes : T.erase v ⊆ S := he ▸ inter_subset_right
  have hec : (T.erase v).card=r := by rw [card_erase_of_mem hvT,hc]; omega
  have hTV : T⊆V := hsub.trans (insert_subset hv hSV)
  have hsum := tight T hTV hf (he ▸ hec)
  have hsum' := tight (T.erase v) (hes.trans hSV) (hf.mono (by exact erase_subset _ _))
    (by rwa [inter_eq_left.mpr hes])
  have := sum_erase_add _ w hvT
  linarith

end Rank142

/- Oriented midpoint-edge sets of the eighteen ordered prism charts. -/
namespace Rank142.Seven

def prismCharts : List (List (Fin 35)) :=
  [[2,8,21,26,34],[2,8,20,25,34],[2,7,11,15,34],[3,8,15,23,31],[0,11,23,30,31],[1,8,23,28,33],[7,11,15,23,31],[7,13,15,24,31],[0,13,20,25,30],[0,10,13,19,30],[1,7,13,16,33],[7,11,20,23,25],[2,11,20,25,30],[0,11,20,25,34],[0,11,20,23,28],[7,11,16,20,34],[1,8,17,23,31],[7,13,15,22,33]]

end Rank142.Seven

/- Sufficiency of each of the eighteen oriented prism charts. -/

namespace Rank142.Seven
open Finset

theorem five_cover_prisms : ∀ C ∈ prismCharts, ∀ U ∈ (univ : Finset (Fin 7)).powersetCard 5,
    ∃ i∈C, (triple i).1∈U ∧ (triple i).2.1∈U ∧ (triple i).2.2∈U := by decide +kernel

theorem prism_chart_cut {C : List (Fin 35)} (hC : C∈prismCharts) (x : Fin 7 → ℕ)
    (hx : Function.Injective x) (h : ∀ i∈C, edge (fun j => (x j : ℝ)) i)
    (A : Finset ℕ) (hA : ThreeAPFree (A : Set ℕ)) : (A ∩ univ.image x).card ≤ 4 := by
  apply Rank142.modeled_cut (p:=x) hx (fun _ _ _ he => he) _ A hA
  intro U hU
  obtain ⟨i,hi,h₁,h₂,h₃⟩ := five_cover_prisms C hC U hU
  refine ⟨_,h₁,_,h₂,_,h₃,(triple_ordered i).1.ne,?_⟩
  have he : (x (triple i).1:ℝ) + x (triple i).2.2 =
      (x (triple i).2.1:ℝ) + x (triple i).2.1 := by simpa [edge,two_mul] using h i hi
  exact_mod_cast he

end Rank142.Seven

/- Necessity certificates for the 122 minimal ordered seven-point templates.
Each derived equation is witnessed by an exact integral linear combination
of the midpoint equations in the template. -/
namespace Rank142.Seven

private abbrev Form := Fin 7 → ℤ

private def unitRow (i : Fin 7) : Form := fun j => if j = i then 1 else 0

private def edgeRow (e : Fin 35) : Form :=
  let t := triple e
  fun j => unitRow t.1 j + unitRow t.2.2 j - 2*unitRow t.2.1 j

private def rayRow (p : Fin 7 → ℕ) (k : Fin 7) : Form :=
  fun j => (p 6:ℤ) * (unitRow k j - unitRow 0 j) -
    (p k:ℤ) * (unitRow 6 j-unitRow 0 j)

private def value (x : Fin 7 → ℝ) (f : Form) : ℝ := ∑ j, (f j:ℝ)*x j

private theorem val_add (x : Fin 7 → ℝ) (f g : Form) :
    value x (fun i => f i + g i) = value x f + value x g := by
  simp [value, add_mul, Finset.sum_add_distrib]

private theorem val_sub (x : Fin 7 → ℝ) (f g : Form) :
    value x (fun i => f i - g i) = value x f - value x g := by
  simp [value, sub_mul, Finset.sum_sub_distrib]

private theorem val_scale (x : Fin 7 → ℝ) (a : ℤ) (f : Form) :
    value x (fun i => a * f i) = (a:ℝ) * value x f := by
  simp [value, mul_assoc, Finset.mul_sum]

private theorem val_unit (x : Fin 7 → ℝ) (k : Fin 7) : value x (unitRow k) = x k := by
  simp [value, unitRow, ite_mul, Int.cast_ite]

private theorem val_edge (x : Fin 7 → ℝ) (e : Fin 35) :
    value x (edgeRow e) = 0 ↔ edge x e := by
  simp only [edgeRow, val_sub, val_add, val_scale, val_unit, Int.cast_ofNat, sub_eq_zero, edge]

private theorem val_ray (x : Fin 7 → ℝ) (p : Fin 7 → ℕ) (i : Fin 7) :
    value x (rayRow p i) = 0 ↔ (p 6:ℝ)*(x i-x 0) = (p i:ℝ)*(x 6-x 0) := by
  unfold rayRow
  rw [val_sub x (fun j => (p 6:ℤ)*(unitRow i j-unitRow 0 j))
        (fun j => (p i:ℤ)*(unitRow 6 j-unitRow 0 j)),
      val_scale x (p 6:ℤ) (fun j => unitRow i j-unitRow 0 j),
      val_scale x (p i:ℤ) (fun j => unitRow 6 j-unitRow 0 j),
      val_sub x (unitRow i) (unitRow 0), val_sub x (unitRow 6) (unitRow 0)]
  simp [val_unit, sub_eq_zero]

private abbrev Term := Fin 35 × ℤ
private abbrev Witness := ℤ × List Term

private def combination : List Term → Form
  | [] => fun _ => 0
  | t :: ts => fun i => t.2 * edgeRow t.1 i + combination ts i

private theorem combination_sound {x : Fin 7 → ℝ} (terms : List Term)
    (he : ∀ t ∈ terms, edge x t.1) : value x (combination terms) = 0 := by
  induction terms with
  | nil => simp [combination, value]
  | cons t ts ih =>
    rw [combination, val_add, val_scale, (val_edge x t.1).2 (he t (by simp)),
      ih (fun a ha => he a (by simp [ha]))]
    simp

private def checks (t : BitVec 35) (r : Form) (w : Witness) : Bool :=
  decide (w.1 ≠ 0) && w.2.all (fun p => t.getLsbD p.1.val) &&
    decide (∀ j, w.1*r j = combination w.2 j)

private theorem checks_sound {t : BitVec 35} {r : Form} {w : Witness} {x : Fin 7 → ℝ}
    (hs : t &&& actualMask x = t) (h : checks t r w = true) : value x r = 0 := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hm⟩, hi⟩ := h
  have hsource : value x (combination w.2) = 0 :=
    combination_sound w.2 (fun e he => edge_of_bit hs e.1 (hm e he))
  rw [←funext hi, val_scale] at hsource
  exact (mul_eq_zero.mp hsource).resolve_left (by exact_mod_cast hn)

private def checksAll (t : BitVec 35) : List Form → List Witness → Bool
  | [], [] => true
  | a::as, w::ws => checks t a w && checksAll t as ws
  | _, _ => false

private theorem checksAll_sound {t : BitVec 35} {x : Fin 7 → ℝ} (hs : t &&& actualMask x=t)
    (rows : List Form) (ws : List Witness) (hc : checksAll t rows ws = true) :
    ∀ r ∈ rows, value x r = 0 := by
  induction rows generalizing ws with
  | nil => simp
  | cons a rows ih =>
    cases ws with
    | nil => simp [checksAll] at hc
    | cons w ws =>
      obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp hc
      intro r hmem
      rcases List.mem_cons.mp hmem with rfl|h
      · exact checks_sound hs ha
      · exact ih ws hr r h

private abbrev Record := BitVec 35 × ℕ × List Witness

private def targets (code : ℕ) : List Form :=
  if code < prismCharts.length then (prismCharts[code]!).map edgeRow
  else List.ofFn (rayRow (Rank142.isolatedRays[code-prismCharts.length]!))

private def ok (r : Record) : Bool :=
  decide (r.2.1 < prismCharts.length + Rank142.isolatedRays.length) &&
    checksAll r.1 (targets r.2.1) r.2.2

private def batch0 : List Record :=
  [
   (34676865,8,[(1,[(0,1)]),(1,[(13,1)]),(1,[(20,1)]),(1,[(0,1),(7,-1),(16,1),(20,1)]),(1,[(0,1),(7,-2),(13,1),(16,2)])]),
   (34684930,47,[(1,[]),(1,[(1,-12),(14,-3),(20,-6)]),(1,[(1,-8),(14,-5),(16,-6),(20,-10),(25,6)]),(1,[(1,-6),(14,-6),(20,-12)]),(1,[(1,-4),(14,-7),(16,6),(20,-14),(25,12)]),(1,[(14,-9)]),(1,[])]),
   (37797892,49,[(1,[]),(1,[(2,-12),(14,-3),(22,-6)]),(1,[(2,-10),(14,-4),(15,-12),(22,-8),(25,-6)]),(1,[(2,-8),(14,-5),(15,-6),(22,-10),(25,-12)]),(1,[(2,-6),(14,-6),(22,-12)]),(1,[(14,-9)]),(1,[])]),
   (41976897,30,[(1,[]),(1,[(0,-4),(6,-2),(23,-1)]),(1,[(0,-1),(6,-4),(23,-2)]),(1,[(0,2),(6,-6),(15,7),(23,-3)]),(1,[(0,-2),(6,-1),(23,-4)]),(1,[(0,4),(6,-12),(10,7),(15,14),(23,-6)]),(1,[])]),
   (41977986,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(7,1),(11,-1),(15,-1),(23,1)])]),
   (42993792,11,[(1,[(7,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(23,1)]),(2,[(7,-1),(11,1),(20,1),(23,-1)])]),
   (50332738,48,[(1,[]),(1,[(1,-12),(10,-6),(24,-3)]),(1,[(1,-2),(6,-7),(10,-8),(24,-4),(25,7)]),(1,[(1,-3),(10,-12),(24,-6)]),(1,[(1,-4),(6,7),(10,-16),(24,-8),(25,14)]),(1,[(1,-6),(10,-3),(24,-12)]),(1,[])]),
   (50339970,7,[(1,[(7,1)]),(1,[(13,1)]),(3,[(1,-1),(7,2),(13,-1),(24,1),(25,-2)]),(1,[(24,1)]),(3,[(1,-1),(7,-1),(13,2),(24,-2),(25,-2)])])]

private theorem batch0_ok : batch0.all ok = true := by decide +kernel

private def batch1 : List Record :=
  [
   (51421312,7,[(1,[(7,1)]),(1,[(13,1)]),(1,[(15,1)]),(1,[(24,1)]),(1,[(7,-1),(13,1),(15,1),(24,-1)])]),
   (75499650,53,[(1,[]),(1,[(1,-12),(11,-6)]),(1,[(7,-8),(11,-8),(26,8)]),(1,[(11,-12)]),(1,[(1,-6),(11,-3),(23,-12)]),(1,[(7,8),(11,-16),(26,16)]),(1,[])]),
   (269008960,58,[(1,[]),(1,[(6,-14),(14,-2),(15,12),(19,6),(28,-4)]),(1,[(6,-12),(14,-3),(28,-6)]),(1,[(6,-10),(14,-4),(15,6),(19,-6),(28,-8)]),(1,[(6,-6),(14,-6),(28,-12)]),(1,[(14,-9)]),(1,[])]),
   (269525120,45,[(1,[]),(1,[(7,-10),(13,-4),(15,12),(20,6),(28,4)]),(1,[(7,-6),(13,-6),(28,6)]),(1,[(7,-2),(13,-8),(15,6),(20,-6),(28,8)]),(1,[(13,-9)]),(1,[(7,6),(13,-12),(28,12)]),(1,[])]),
   (269551624,33,[(1,[]),(1,[(3,-6),(11,-6),(20,6)]),(1,[(3,-2),(11,-8),(16,-12),(20,8),(28,-6)]),(1,[(11,-9)]),(1,[(3,2),(11,-10),(16,-6),(20,10),(28,-12)]),(1,[(3,6),(11,-12),(20,12)]),(1,[])]),
   (269557889,8,[(1,[(0,1)]),(1,[(13,1)]),(1,[(20,1)]),(1,[(0,1),(7,-1),(16,1),(20,1)]),(1,[(0,1),(7,-2),(13,1),(16,2)])]),
   (276857921,30,[(1,[]),(1,[(0,-4),(6,-2),(23,-1)]),(1,[(0,-1),(6,-4),(23,-2)]),(1,[(0,2),(6,-6),(15,7),(23,-3)]),(1,[(0,-2),(6,-1),(23,-4)]),(1,[(0,4),(6,-12),(10,7),(15,14),(23,-6)]),(1,[])]),
   (277874689,14,[(1,[(0,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(23,1)]),(1,[(0,1),(11,-1),(20,1),(23,1)])])]

private theorem batch1_ok : batch1.all ok = true := by decide +kernel

private def batch2 : List Record :=
  [
   (277940352,11,[(1,[(7,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(23,1)]),(2,[(7,-1),(11,1),(20,1),(23,-1)])]),
   (285280264,33,[(1,[]),(1,[(3,-12),(24,-6)]),(1,[(3,-10),(16,-12),(24,-8),(28,-6)]),(1,[(11,-9)]),(1,[(3,-8),(16,-6),(24,-10),(28,-12)]),(1,[(3,-6),(24,-12)]),(1,[])]),
   (286328832,33,[(1,[]),(1,[(11,-12),(20,12),(24,6)]),(1,[(11,-10),(16,-12),(20,10),(24,2),(28,-6)]),(1,[(11,-9)]),(1,[(11,-8),(16,-6),(20,8),(24,-2),(28,-12)]),(1,[(11,-6),(20,6),(24,-6)]),(1,[])]),
   (303046785,8,[(1,[(0,1)]),(1,[(13,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(0,-1),(13,1),(20,-2),(25,2)])]),
   (310412289,30,[(1,[]),(1,[(0,-6),(15,-4),(23,-1),(25,-2)]),(1,[(0,-5),(15,-8),(23,-2),(25,-4)]),(1,[(0,-4),(15,-5),(23,-3),(25,-6)]),(1,[(0,-3),(15,-2),(23,-4),(25,-1)]),(1,[(0,-8),(10,7),(15,-10),(23,-6),(25,-12)]),(1,[])]),
   (318900228,52,[(1,[]),(1,[(2,-8),(11,-8),(17,4),(24,2),(25,8)]),(1,[(2,-6),(11,-6),(17,-8),(24,-4),(25,6)]),(1,[(11,-11)]),(1,[(2,6),(11,-16),(17,8),(24,4),(25,16)]),(1,[(2,-4),(11,-4),(17,2),(24,-10),(25,4)]),(1,[])]),
   (1074270274,57,[(1,[]),(1,[(1,-14),(6,-1),(12,-4),(19,-7),(30,-2)]),(1,[(6,-12),(12,-6),(30,-3)]),(1,[(1,-7),(6,-2),(12,-8),(19,-14),(30,-4)]),(1,[(6,-3),(12,-12),(30,-6)]),(1,[(6,-6),(12,-3),(30,-12)]),(1,[])]),
   (1074274370,55,[(1,[]),(1,[(1,-16),(13,-4),(19,-8)]),(1,[(6,-12),(13,-6)]),(1,[(1,-8),(13,-8),(19,-16)]),(1,[(13,-12)]),(1,[(6,-6),(13,-3),(30,-12)]),(1,[])])]

private theorem batch2_ok : batch2.all ok = true := by decide +kernel

private def batch3 : List Record :=
  [
   (1074275329,9,[(1,[(0,1)]),(1,[(10,1)]),(1,[(13,1)]),(1,[(19,1)]),(1,[(0,1),(10,-2),(13,1),(19,2)])]),
   (1074831424,8,[(3,[(6,2),(13,1),(15,-4),(20,-2),(30,-1)]),(1,[(13,1)]),(1,[(20,1)]),(3,[(6,1),(13,-1),(15,-2),(20,2),(30,1)]),(1,[(30,1)])]),
   (1074831488,45,[(1,[]),(1,[(7,-14),(15,12),(20,6),(30,-4)]),(1,[(7,-12),(30,-6)]),(1,[(7,-10),(15,6),(20,-6),(30,-8)]),(1,[(13,-9)]),(1,[(7,-6),(30,-12)]),(1,[])]),
   (1074864257,8,[(1,[(0,1)]),(1,[(13,1)]),(1,[(20,1)]),(1,[(0,1),(7,-1),(16,1),(20,1)]),(1,[(0,1),(7,-2),(13,1),(16,2)])]),
   (1108346884,12,[(1,[(2,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(2,-1),(11,1),(20,-2),(25,1)])]),
   (1108353025,8,[(1,[(0,1)]),(1,[(13,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(0,-1),(13,1),(20,-2),(25,2)])]),
   (1111558152,43,[(1,[]),(1,[(3,-6),(11,-8),(16,4),(22,6),(25,8)]),(1,[(3,-2),(11,-10),(16,-6),(22,2),(25,10)]),(1,[(11,-11)]),(1,[(3,2),(11,-12),(16,6),(22,-2),(25,12)]),(1,[(3,10),(11,-16),(16,8),(22,12),(25,16)]),(1,[])]),
   (1343266816,45,[(1,[]),(1,[(13,-14),(15,12),(20,6),(28,14),(30,10)]),(1,[(13,-12),(28,12),(30,6)]),(1,[(13,-10),(15,6),(20,-6),(28,10),(30,2)]),(1,[(13,-9)]),(1,[(13,-6),(28,6),(30,-6)]),(1,[])])]

private theorem batch3_ok : batch3.all ok = true := by decide +kernel

private def batch4 : List Record :=
  [
   (1343293444,12,[(1,[(2,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(16,-1),(20,1),(28,-1)]),(1,[(2,-1),(11,1),(16,-1),(20,-1),(28,-1)])]),
   (1343299585,8,[(1,[(0,1)]),(1,[(13,1)]),(1,[(20,1)]),(1,[(16,-1),(20,1),(28,-1)]),(1,[(0,-1),(13,1),(16,-2),(28,-2)])]),
   (2148598020,37,[(1,[]),(1,[(2,-6),(8,-6),(16,6)]),(1,[(8,-9)]),(1,[(2,2),(8,-10),(16,10),(20,-6),(31,6)]),(1,[(2,6),(8,-12),(16,12)]),(1,[(2,10),(8,-14),(16,14),(20,6),(31,12)]),(1,[])]),
   (2155905288,3,[(1,[(3,1)]),(1,[(8,1)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(3,1),(8,-1),(15,1),(23,1)])]),
   (2155907200,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(7,1),(11,-1),(15,-1),(23,1)])]),
   (2156003586,16,[(1,[(1,1)]),(1,[(8,1)]),(1,[(17,1)]),(1,[(23,1)]),(1,[(1,1),(8,-1),(17,1),(23,1)])]),
   (2156921092,37,[(1,[]),(1,[(2,-12),(23,-6)]),(1,[(8,-9)]),(1,[(2,-8),(20,-6),(23,-10),(31,6)]),(1,[(2,-6),(23,-12)]),(1,[(2,-4),(20,6),(23,-14),(31,12)]),(1,[])]),
   (2156923010,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(1,-1),(7,1),(20,-1)]),(1,[(23,1)]),(1,[(1,1),(11,-1),(20,1),(23,1)])])]

private theorem batch4_ok : batch4.all ok = true := by decide +kernel

private def batch5 : List Record :=
  [
   (2156986624,37,[(1,[]),(1,[(8,-12),(16,12),(23,6)]),(1,[(8,-9)]),(1,[(8,-8),(16,8),(20,-6),(23,-2),(31,6)]),(1,[(8,-6),(16,6),(23,-6)]),(1,[(8,-4),(16,4),(20,6),(23,-10),(31,12)]),(1,[])]),
   (2164294722,46,[(1,[]),(1,[(1,-8),(10,-4),(24,-2)]),(1,[(1,-5),(10,-6),(15,-7),(24,-3)]),(1,[(1,-2),(10,-8),(24,-4)]),(1,[(1,-10),(6,14),(10,-12),(15,-14),(24,-6)]),(1,[(1,-4),(10,-2),(24,-8)]),(1,[])]),
   (2164301952,7,[(1,[(7,1)]),(1,[(13,1)]),(1,[(15,1)]),(1,[(24,1)]),(1,[(7,-1),(13,1),(15,1),(24,-1)])]),
   (2164786242,46,[(1,[]),(1,[(1,-8),(10,-4),(24,-2)]),(1,[(1,2),(6,-7),(10,-6),(19,7),(24,-3)]),(1,[(1,-2),(10,-8),(24,-4)]),(1,[(1,4),(10,-12),(19,14),(24,-6)]),(1,[(1,-4),(10,-2),(24,-8)]),(1,[])]),
   (2164819008,46,[(1,[]),(1,[(6,-8),(10,-4),(15,8),(19,8),(24,-2)]),(1,[(6,-5),(10,-6),(15,-2),(19,5),(24,-3)]),(1,[(6,-2),(10,-8),(15,2),(19,2),(24,-4)]),(1,[(6,4),(10,-12),(15,-4),(19,10),(24,-6)]),(1,[(6,-4),(10,-2),(15,4),(19,4),(24,-8)]),(1,[])]),
   (2189459586,6,[(1,[(7,1)]),(1,[(1,1),(15,1),(23,1),(25,2)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(1,-1),(7,1),(15,-2),(25,-2)])]),
   (2190475394,6,[(1,[(7,1)]),(1,[(7,1),(20,-1),(23,1),(25,2)]),(1,[(1,-1),(7,1),(20,-1)]),(1,[(23,1)]),(1,[(1,1),(7,-1),(20,2),(25,-2)])]),
   (2190475528,3,[(1,[(3,1)]),(1,[(8,1)]),(2,[(3,-1),(8,1),(20,1),(23,-1),(25,-2)]),(1,[(23,1)]),(2,[(3,1),(8,-1),(20,1),(23,1),(25,-2)])])]

private theorem batch5_ok : batch5.all ok = true := by decide +kernel

private def batch6 : List Record :=
  [
   (2190508160,6,[(1,[(7,1)]),(1,[(7,1),(20,-1),(23,1),(25,2)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(15,-1),(20,1),(25,-2)])]),
   (2222983297,4,[(1,[(0,1)]),(1,[(11,1)]),(1,[(23,1)]),(1,[(7,-1),(11,1),(26,-1)]),(2,[(0,1),(7,1),(11,-2),(23,2),(26,1)])]),
   (2231410689,7,[(1,[(0,1),(15,2),(26,1)]),(1,[(13,1)]),(1,[(15,1)]),(1,[(24,1)]),(1,[(0,-1),(13,1),(15,-1),(24,-1),(26,-1)])]),
   (2685403396,1,[(1,[(2,1)]),(1,[(8,1)]),(1,[(20,1)]),(3,[(2,1),(8,-1),(20,2),(29,1),(31,-2)]),(3,[(2,-1),(8,1),(20,-2),(29,2),(31,-4)])]),
   (2751528976,36,[(1,[]),(1,[(4,-9)]),(1,[(4,-6),(16,-12),(29,-6)]),(1,[(4,-4),(16,-8),(26,-6),(29,-10),(31,6)]),(1,[(4,-3),(16,-6),(29,-12)]),(1,[(4,-2),(16,-4),(26,6),(29,-14),(31,12)]),(1,[])]),
   (2753593352,18,[(1,[]),(1,[(3,-8),(15,4),(21,-6),(26,8)]),(1,[(3,-6),(15,-4),(21,-8),(26,6)]),(1,[(3,-4),(15,2),(21,-10),(26,4)]),(1,[(3,-3),(15,-2),(21,-4),(26,3),(29,-7)]),(1,[(3,-2),(15,8),(21,-12),(26,16)]),(1,[])]),
   (3221260292,12,[(1,[(2,1)]),(1,[(11,1)]),(3,[(2,-2),(11,2),(15,-1),(30,-2),(31,-1)]),(3,[(2,-1),(11,1),(15,-2),(30,-1),(31,-2)]),(1,[(30,1)])]),
   (3222315009,8,[(1,[(0,1)]),(1,[(13,1)]),(1,[(20,1)]),(2,[(0,1),(13,-1),(20,2),(30,1)]),(1,[(30,1)])])]

private theorem batch6_ok : batch6.all ok = true := by decide +kernel

private def batch7 : List Record :=
  [
   (3229616129,4,[(1,[(0,1)]),(1,[(11,1)]),(1,[(23,1)]),(1,[(30,1)]),(2,[(0,1),(11,-1),(23,2),(30,-1)])]),
   (3254788162,42,[(1,[]),(1,[(1,-8),(6,-2),(13,-3),(25,-4)]),(1,[(6,-8),(13,-4)]),(1,[(6,-4),(13,-6),(25,-8)]),(1,[(13,-8)]),(1,[(6,-4),(13,-2),(30,-8)]),(1,[])]),
   (3254910992,19,[(1,[]),(1,[(4,-9)]),(1,[(4,-6),(17,-12),(30,-6)]),(1,[(4,-5),(17,-10),(25,-12),(30,-8),(31,-6)]),(1,[(4,-4),(17,-8),(25,-6),(30,-10),(31,-12)]),(1,[(4,-3),(17,-6),(30,-12)]),(1,[])]),
   (3255861252,12,[(1,[(2,1)]),(1,[(2,1),(20,2),(25,-1),(30,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(30,1)])]),
   (3263234050,31,[(1,[]),(1,[(1,-8),(16,-2),(23,-3),(25,-4)]),(1,[(1,-6),(16,-7),(23,-5),(25,-3)]),(1,[(1,-5),(16,-4),(23,-6),(25,-8)]),(1,[(1,-4),(16,-1),(23,-7),(25,-2)]),(2,[(1,-6),(16,-7),(23,-5),(25,-3),(30,-11)]),(1,[])]),
   (8590008450,10,[(1,[(1,1)]),(1,[(7,1)]),(1,[(13,1)]),(1,[(16,1)]),(1,[(1,1),(7,-2),(13,1),(16,2)])]),
   (8594169984,17,[(1,[(7,1)]),(1,[(13,1)]),(1,[(15,1)]),(1,[(22,1)]),(1,[(7,-1),(13,1),(15,1),(22,-1)])]),
   (8594653249,56,[(1,[]),(1,[(0,-14),(6,-7),(19,-1),(22,-4),(33,-2)]),(1,[(0,-5),(6,-14),(19,-2),(22,-8),(33,-4)]),(1,[(0,-12),(6,-6),(19,-14),(22,-10),(33,-5)]),(1,[(0,-10),(6,-5),(19,-4),(22,-16),(33,-8)]),(1,[(0,-6),(6,-3),(19,-7),(22,-5),(33,-14)]),(1,[])])]

private theorem batch7_ok : batch7.all ok = true := by decide +kernel

private def batch8 : List Record :=
  [
   (8598358146,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(7,1),(11,-1),(15,-1),(23,1)])]),
   (8598847553,54,[(1,[]),(1,[(0,-16),(6,-8),(23,-4)]),(1,[(0,-4),(6,-16),(23,-8)]),(1,[(0,-12),(6,-6),(19,-14),(23,-10)]),(1,[(0,-8),(6,-4),(23,-16)]),(1,[(0,-6),(6,-3),(19,-7),(23,-5),(33,-14)]),(1,[])]),
   (8598849664,44,[(1,[]),(1,[(11,-16),(19,16),(23,8)]),(1,[(7,-12),(11,-3),(33,-6)]),(1,[(11,-12)]),(1,[(11,-8),(19,8),(23,-8)]),(1,[(11,-6),(33,-12)]),(1,[])]),
   (8599371841,40,[(1,[]),(1,[(0,-4),(6,-2),(23,-1)]),(1,[(0,-1),(6,-4),(23,-2)]),(3,[(0,-8),(6,-4),(20,-14),(23,-2),(33,-7)]),(1,[(0,-2),(6,-1),(23,-4)]),(3,[(0,-4),(6,-2),(20,-7),(23,-1),(33,-14)]),(1,[])]),
   (8599373954,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(1,-1),(7,1),(20,-1)]),(1,[(23,1)]),(1,[(1,1),(11,-1),(20,1),(23,1)])]),
   (8599406720,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(7,1),(11,-1),(15,-1),(23,1)])]),
   (8631877762,6,[(1,[(7,1)]),(3,[(1,1),(7,2),(23,2),(25,4),(33,1)]),(3,[(1,-2),(7,2),(23,-1),(25,-2),(33,1)]),(1,[(23,1)]),(3,[(1,1),(7,-1),(23,2),(25,-2),(33,-2)])]),
   (8631877896,3,[(1,[(3,1)]),(1,[(8,1)]),(3,[(3,-2),(8,2),(23,-1),(25,-2),(33,-1)]),(1,[(23,1)]),(3,[(3,1),(8,-1),(23,2),(25,-2),(33,-1)])])]

private theorem batch8_ok : batch8.all ok = true := by decide +kernel

private def batch9 : List Record :=
  [
   (8632959104,6,[(1,[(7,1)]),(1,[(7,1),(20,-1),(23,1),(25,2)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(15,-1),(20,1),(25,-2)])]),
   (8859459585,41,[(1,[]),(1,[(0,-10),(13,-2),(15,-4),(20,-2),(28,2)]),(1,[(0,-6),(13,-4),(15,-8),(20,-4),(28,4)]),(1,[(0,-2),(13,-6),(15,2),(20,-6),(28,6)]),(1,[(13,-7)]),(1,[(0,6),(13,-10),(15,8),(20,4),(28,10)]),(1,[])]),
   (8866758914,5,[(1,[(1,1)]),(1,[(8,1)]),(1,[(23,1)]),(1,[(28,1)]),(1,[(1,1),(8,-1),(23,2),(28,-2)])]),
   (8891957380,32,[(1,[]),(1,[(2,-2),(7,-6),(15,7),(25,2),(33,-3)]),(1,[(2,1),(7,-8),(15,2),(25,-1),(33,-4)]),(1,[(2,4),(7,-10),(15,8),(25,-4),(33,-5)]),(1,[(2,7),(7,-12),(15,14),(25,4),(33,-6)]),(1,[(2,2),(7,-5),(15,4),(25,-2),(33,-8)]),(1,[])]),
   (8892973072,21,[(1,[]),(1,[(4,-9)]),(1,[(4,-7),(20,-14),(25,12),(28,6),(33,-4)]),(1,[(4,-6),(20,-12),(33,-6)]),(1,[(4,-5),(20,-10),(25,6),(28,-6),(33,-8)]),(1,[(4,-3),(20,-6),(33,-12)]),(1,[])]),
   (9160392964,26,[(1,[]),(1,[(2,-4),(8,-6),(15,8),(25,4)]),(1,[(8,-8)]),(1,[(2,4),(8,-10),(15,8),(25,-4)]),(1,[(2,8),(8,-12),(15,16),(25,8)]),(1,[(2,2),(8,-5),(15,4),(25,-2),(33,-8)]),(1,[])]),
   (9162457096,20,[(1,[]),(1,[(3,-12),(21,-3),(33,-6)]),(1,[(3,-8),(21,-16),(25,14),(29,7),(33,-4)]),(1,[(3,-6),(21,-12),(33,-3)]),(1,[(3,-4),(21,-8),(25,7),(29,-7),(33,-2)]),(1,[(3,-3),(21,-6),(33,-12)]),(1,[])]),
   (9193914628,50,[(1,[]),(1,[(2,-12),(8,-3),(29,-6)]),(1,[(8,-12)]),(1,[(8,-8),(26,-16),(33,-8)]),(1,[(8,-6),(29,-12)]),(1,[(8,-4),(26,-8),(33,-16)]),(1,[])])]

private theorem batch9_ok : batch9.all ok = true := by decide +kernel

private def batch10 : List Record :=
  [
   (9194176516,34,[(1,[]),(1,[(2,-12),(18,-3),(29,-6)]),(1,[(2,-6),(18,-12),(29,-3)]),(1,[(2,-4),(18,-8),(26,-14),(29,-2),(33,-7)]),(1,[(2,-3),(18,-6),(29,-12)]),(1,[(2,-2),(18,-4),(26,-7),(29,-1),(33,-14)]),(1,[])]),
   (9196044296,18,[(1,[]),(1,[(3,-8),(15,4),(21,-6),(26,8)]),(1,[(3,-6),(15,-4),(21,-8),(26,6)]),(1,[(3,-4),(15,2),(21,-10),(26,4)]),(1,[(3,-3),(15,-2),(21,-4),(26,3),(29,-7)]),(1,[(3,-2),(15,8),(21,-12),(26,16)]),(1,[])]),
   (10745806913,40,[(1,[]),(1,[(0,-4),(6,-2),(23,-1)]),(1,[(0,-1),(6,-4),(23,-2)]),(3,[(0,-8),(6,-4),(23,-16),(31,14),(33,7)]),(1,[(0,-2),(6,-1),(23,-4)]),(3,[(0,-4),(6,-2),(23,-8),(31,7),(33,-7)]),(1,[])]),
   (10745809026,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(7,1),(11,-1),(23,1),(31,-1)]),(1,[(23,1)]),(1,[(31,1)])]),
   (10779363456,6,[(1,[(7,1)]),(1,[(11,1)]),(1,[(7,1),(11,-1),(23,1),(31,-1)]),(1,[(23,1)]),(1,[(31,1)])]),
   (10779394176,6,[(1,[(7,1)]),(1,[(7,1),(15,-1),(23,1),(31,-1)]),(1,[(15,1)]),(1,[(23,1)]),(1,[(31,1)])]),
   (11276419080,18,[(1,[]),(1,[(3,-8),(15,-4),(21,2),(29,-8),(31,8)]),(1,[(3,-6),(15,-10),(21,-2),(29,-6),(31,6)]),(1,[(3,-4),(15,-2),(21,-6),(29,-4),(31,4)]),(1,[(3,-3),(15,-5),(21,-1),(29,-10),(31,3)]),(1,[(3,-2),(15,-8),(21,4),(29,-16),(31,16)]),(1,[])]),
   (17179904132,2,[(1,[(2,1)]),(1,[(7,1)]),(1,[(11,1)]),(1,[(15,1)]),(1,[(2,1),(7,-2),(11,1),(15,2)])])]

private theorem batch10_ok : batch10.all ok = true := by decide +kernel

private def batch11 : List Record :=
  [
   (17179911169,39,[(1,[]),(3,[(0,-16),(10,-4),(13,-1),(15,-8),(34,-2)]),(3,[(0,-8),(10,-8),(13,-2),(15,-16),(34,-4)]),(1,[(10,-4),(13,-1),(34,-2)]),(1,[(13,-4)]),(1,[(13,-2),(34,-4)]),(1,[])]),
   (17180952641,13,[(1,[(0,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(0,-1),(6,1),(15,-2)]),(1,[(0,-2),(6,1),(11,1),(15,-2),(20,-2)])]),
   (17180985472,15,[(1,[(7,1)]),(1,[(11,1)]),(1,[(16,1)]),(1,[(20,1)]),(1,[(7,-1),(11,1),(16,1),(20,-1)])]),
   (17188817024,2,[(1,[(11,1),(19,-1),(23,-1)]),(1,[(7,1)]),(1,[(11,1)]),(1,[(15,1)]),(1,[(7,-2),(11,2),(15,2),(19,-1),(23,-1)])]),
   (17189306401,38,[(1,[]),(3,[(0,-16),(5,-8),(20,-4),(23,-1),(34,-2)]),(3,[(0,-5),(5,-16),(20,-8),(23,-2),(34,-4)]),(3,[(0,-10),(5,-5),(20,-16),(23,-4),(34,-8)]),(3,[(0,-8),(5,-4),(20,-2),(23,-14),(34,-1)]),(3,[(0,-4),(5,-2),(20,-1),(23,-7),(34,-14)]),(1,[])]),
   (17189308545,11,[(1,[(7,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(23,1)]),(2,[(7,-1),(11,1),(20,1),(23,-1)])]),
   (17214472452,1,[(1,[(2,1)]),(1,[(8,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(2,-1),(8,1),(20,-2),(25,2)])]),
   (17214474241,13,[(1,[(0,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(0,-1),(11,1),(20,-2),(25,1)])])]

private theorem batch11_ok : batch11.all ok = true := by decide +kernel

private def batch12 : List Record :=
  [
   (17222860929,11,[(1,[(7,1)]),(1,[(7,1),(20,-1),(23,1),(25,2)]),(1,[(20,1)]),(1,[(23,1)]),(1,[(25,1)])]),
   (17222926592,1,[(1,[(8,1),(16,-1),(23,-1)]),(1,[(8,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(16,1),(20,-2),(23,1),(25,2)])]),
   (17249075460,0,[(1,[(2,1)]),(1,[(8,1)]),(1,[(21,1)]),(1,[(26,1)]),(1,[(2,1),(8,-1),(21,2),(26,-2)])]),
   (17449419012,1,[(1,[(2,1)]),(1,[(8,1)]),(1,[(20,1)]),(1,[(16,-1),(20,1),(28,-1)]),(1,[(2,-1),(8,1),(16,-2),(28,-2)])]),
   (17449420801,11,[(1,[(0,1),(16,2),(28,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(0,-1),(11,1),(20,-1),(28,1)]),(1,[(16,-1),(20,1),(28,-1)])]),
   (17457742084,1,[(1,[(2,1)]),(1,[(8,1)]),(1,[(20,1)]),(1,[(2,1),(8,-1),(20,1),(23,1),(28,-1)]),(1,[(2,1),(8,-1),(23,2),(28,-2)])]),
   (17457807616,1,[(1,[(8,1),(16,-1),(23,-1)]),(1,[(8,1)]),(1,[(20,1)]),(1,[(16,-1),(20,1),(28,-1)]),(1,[(16,-1),(23,1),(28,-2)])]),
   (17491296512,1,[(1,[(8,1),(20,-1),(23,-1),(25,1),(28,1)]),(1,[(8,1)]),(1,[(20,1)]),(1,[(25,1)]),(1,[(20,-1),(23,1),(25,1),(28,-1)])])]

private theorem batch12_ok : batch12.all ok = true := by decide +kernel

private def batch13 : List Record :=
  [
   (17716772994,24,[(1,[]),(3,[(1,-7),(7,-8),(15,7),(29,-2),(34,-4)]),(1,[(7,-4),(29,-1),(34,-2)]),(3,[(1,7),(7,-16),(15,14),(29,-4),(34,-8)]),(1,[(7,-2),(29,-4),(34,-1)]),(1,[(7,-1),(29,-2),(34,-4)]),(1,[])]),
   (17717788802,24,[(1,[]),(3,[(1,-14),(7,-1),(20,-7),(29,-2),(34,-4)]),(1,[(7,-4),(29,-1),(34,-2)]),(3,[(1,-7),(7,-2),(20,-14),(29,-4),(34,-8)]),(1,[(7,-2),(29,-4),(34,-1)]),(1,[(7,-1),(29,-2),(34,-4)]),(1,[])]),
   (17717790785,13,[(1,[(0,1)]),(1,[(11,1)]),(1,[(20,1)]),(1,[(6,-1),(11,1),(29,-1)]),(1,[(0,-1),(6,-1),(11,2),(20,-2),(29,-1)])]),
   (17783849090,51,[(1,[]),(1,[(1,-14),(7,-5),(26,-7),(29,-3),(34,-6)]),(1,[(7,-16),(29,-4),(34,-8)]),(1,[(7,-10),(26,-14),(29,-6),(34,-12)]),(1,[(7,-8),(29,-16),(34,-4)]),(1,[(7,-4),(29,-8),(34,-16)]),(1,[])]),
   (17783980034,35,[(1,[]),(1,[(1,-14),(17,-5),(26,-7),(29,-3),(34,-6)]),(1,[(1,-8),(17,-16),(26,-4),(29,-5),(34,-10)]),(1,[(1,-5),(17,-10),(26,-14),(29,-6),(34,-12)]),(1,[(1,-4),(17,-8),(26,-2),(29,-14),(34,-5)]),(1,[(1,-2),(17,-4),(26,-1),(29,-7),(34,-14)]),(1,[])]),
   (19327387649,13,[(1,[(0,1)]),(1,[(11,1)]),(3,[(0,-2),(11,2),(15,-1),(31,-1),(34,-2)]),(3,[(0,-1),(11,1),(15,-2),(31,-2),(34,-1)]),(1,[(34,1)])]),
   (19327910152,3,[(1,[(3,1)]),(1,[(8,1)]),(1,[(15,1)]),(1,[(3,-1),(8,1),(15,-1),(31,1)]),(1,[(31,1)])]),
   (19328434436,1,[(1,[(2,1)]),(1,[(8,1)]),(1,[(20,1)]),(2,[(15,-1),(20,1),(31,-1)]),(1,[(2,-1),(8,1),(15,-1),(20,-1),(31,-1)])])]

private theorem batch13_ok : batch13.all ok = true := by decide +kernel

private def batch14 : List Record :=
  [
   (19328467202,25,[(1,[]),(1,[(1,-6),(8,-4),(16,4),(20,-2),(31,2)]),(1,[(8,-7)]),(1,[(1,2),(8,-8),(16,8),(20,-4),(31,4)]),(1,[(1,6),(8,-10),(16,10),(20,2),(31,-2)]),(1,[(1,10),(8,-12),(16,12),(20,8),(31,6)]),(1,[])]),
   (19329450017,28,[(1,[]),(1,[(0,-4),(5,-2),(21,-1)]),(1,[(0,-1),(5,-4),(21,-2)]),(1,[(0,-2),(5,-1),(21,-4)]),(3,[(0,-4),(5,-2),(21,-8),(31,-14),(34,-7)]),(3,[(0,-2),(5,-1),(21,-4),(31,-7),(34,-14)]),(1,[])]),
   (19329450241,23,[(1,[]),(1,[(0,-4),(8,-2)]),(1,[(8,-4)]),(1,[(0,-2),(8,-1),(21,-4)]),(3,[(0,-4),(8,-2),(21,-8),(31,-16),(34,-8)]),(3,[(0,-2),(8,-1),(21,-4),(31,-8),(34,-16)]),(1,[])]),
   (19363070080,27,[(1,[]),(1,[(7,-6),(16,8),(21,-1),(25,4),(31,6)]),(1,[(7,-4),(16,3),(21,-3),(25,5),(31,4)]),(1,[(7,-3),(16,4),(21,-4),(25,2),(31,3)]),(1,[(7,-2),(16,5),(21,-5),(25,6),(31,2)]),(1,[(7,-1),(16,6),(21,-6),(25,10),(31,8)]),(1,[])]),
   (19865274369,13,[(1,[(0,1)]),(1,[(11,1)]),(1,[(20,1)]),(2,[(0,1),(11,-1),(20,2),(29,1),(31,-2)]),(2,[(0,-1),(11,1),(20,-2),(29,1),(31,-2)])]),
   (19866386560,27,[(1,[]),(1,[(7,-6),(16,4),(21,3),(29,-4),(31,6)]),(1,[(7,-4),(16,-2),(21,2),(29,-5),(31,4)]),(1,[(7,-3),(16,2),(21,-2),(29,-2),(31,3)]),(1,[(7,-2),(16,-1),(21,1),(29,-6),(31,2)]),(1,[(7,-1),(16,-4),(21,4),(29,-10),(31,8)]),(1,[])]),
   (19899875456,27,[(1,[]),(1,[(7,-6),(21,7),(25,-4),(29,-8),(31,6)]),(1,[(7,-4),(25,2),(29,-3),(31,4)]),(1,[(7,-3),(25,-2),(29,-4),(31,3)]),(1,[(7,-2),(25,1),(29,-5),(31,2)]),(1,[(7,-1),(25,4),(29,-6),(31,8)]),(1,[])]),
   (21474870273,29,[(1,[]),(3,[(0,-14),(10,-4),(15,-7),(32,-1),(34,-2)]),(3,[(0,-7),(10,-8),(15,-14),(32,-2),(34,-4)]),(1,[(10,-4),(32,-1),(34,-2)]),(1,[(10,-2),(32,-4),(34,-1)]),(1,[(10,-1),(32,-2),(34,-4)]),(1,[])])]

private theorem batch14_ok : batch14.all ok = true := by decide +kernel

private def batch15 : List Record :=
  [
   (21475885089,13,[(1,[(0,1)]),(3,[(0,2),(5,1),(20,4),(32,1),(34,2)]),(1,[(20,1)]),(3,[(0,1),(5,-1),(20,2),(32,-1),(34,1)]),(1,[(34,1)])]),
   (21475885185,22,[(1,[]),(3,[(0,-14),(7,-7),(20,-1),(32,-2),(34,-4)]),(3,[(0,-1),(7,-14),(20,-2),(32,-4),(34,-8)]),(3,[(0,-8),(7,-4),(20,-16),(32,-5),(34,-10)]),(3,[(0,-4),(7,-2),(20,-8),(32,-16),(34,-5)]),(3,[(0,-2),(7,-1),(20,-4),(32,-8),(34,-16)]),(1,[])])]

private theorem batch15_ok : batch15.all ok = true := by decide +kernel

private def records : List Record := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15

private theorem records_ok : records.all ok = true := by
  simp [records, batch0_ok, batch1_ok, batch2_ok, batch3_ok, batch4_ok, batch5_ok, batch6_ok, batch7_ok, batch8_ok, batch9_ok, batch10_ok, batch11_ok, batch12_ok, batch13_ok, batch14_ok, batch15_ok]

private theorem records_keys : records.map Prod.fst = templates := by decide +kernel


/-- Every ordered real realization of a minimal template either contains one
of the eighteen prism diagrams or is an affine image of a specific isolated ray. -/
theorem classify_template (x : Fin 7 → ℝ) {t : BitVec 35} (ht : t ∈ templates)
    (hs : t &&& actualMask x = t) :
    (∃ c ∈ prismCharts, ∀ e ∈ c, edge x e) ∨
    (∃ p ∈ Rank142.isolatedRays, ∀ j : Fin 7, (p 6 : ℝ)*(x j-x 0) = (p j:ℝ)*(x 6-x 0)) := by
  rw [← records_keys] at ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  have hok := List.all_eq_true.mp records_ok r hr
  obtain ⟨hcode, hchecks⟩ := Bool.and_eq_true_iff.mp hok
  have hlt := of_decide_eq_true hcode
  have hreal := checksAll_sound hs _ _ hchecks
  by_cases hp : r.2.1 < prismCharts.length
  · left
    have hm := List.getElem_mem hp
    refine ⟨_, hm, ?_⟩
    intro e he
    apply (val_edge x e).mp
    apply hreal
    simp only [targets, if_pos hp, List.mem_map, getElem!_pos prismCharts r.2.1 hp]
    exact ⟨e,he,rfl⟩
  · right
    have hi : r.2.1-prismCharts.length < Rank142.isolatedRays.length := by omega
    have hm := List.getElem_mem hi
    refine ⟨_, hm, ?_⟩
    intro j
    apply (val_ray _ _ _).mp
    apply hreal
    simp only [targets, if_neg hp, List.mem_ofFn, getElem!_pos Rank142.isolatedRays (r.2.1-prismCharts.length) hi]
    exact ⟨j,rfl⟩

end Rank142.Seven
