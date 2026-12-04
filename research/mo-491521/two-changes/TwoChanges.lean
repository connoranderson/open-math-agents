import OMAReductions.R_mo_491521_R2

/-!
# Hamming balls with at most two changes

Hailin Wang posed the volume inequality, formalized by @sarrazola. We use
the notation of @Rainbows4Blood's merged reduction. Their earlier pull
request 159606 reports a wider result for small cutoffs and states the sharp
formula in its first hypothesis. The argument below uses cyclic intervals,
a signed prefix walk and a clipped potential.
-/

namespace HammingIntervals
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

def block {n : ℕ} (a b : Fin n) (s : Fin 2) : Fin n → Fin 2 :=
  fun i => if a ≤ i ∧ i < b then 1-s else s

lemma changes_between {n : ℕ} (x : Fin n → Fin 2) {u v : Fin n}
    (uv : u < v) (different : x u ≠ x v) :
    ∃ i ∈ (univ.filter (fun i : Fin n => ∃ j : Fin n, j.val=i.val+1 ∧ x i ≠ x j)),
      u ≤ i ∧ i < v := by
  let S := (Icc u v).filter (fun i => x i = x u)
  have hu : u ∈ S := by simp [S,uv.le]
  let q := S.max' ⟨_,hu⟩
  have hq : q ∈ S := S.max'_mem _
  obtain ⟨qI,qx⟩ := mem_filter.mp hq
  obtain ⟨uq,qv⟩ := mem_Icc.mp qI
  have tv : q < v := lt_of_le_of_ne qv (by intro eq; exact different (qx.symm.trans (congrArg x eq)))
  let j : Fin n := ⟨q.val+1,by omega⟩
  have jval : j.val = q.val+1 := rfl
  have qj : x q ≠ x j := by
    intro eq
    have hj : j ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm.trans qx⟩
    have bound : j ≤ q := S.le_max' j hj
    change j.val ≤ q.val at bound
    omega
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,j,rfl,qj⟩,uq,tv⟩

lemma incompatible {n : ℕ} (x : Fin n → Fin 2) {a i j z : Fin n}
    (ai : a < i) (ij : i < j) (jz : j < z)
    (h1 : x a ≠ x i) (h2 : x i ≠ x j) (h3 : x j ≠ x z) :
    3 ≤ jumps x := by
  obtain ⟨u,hu,_,ui⟩ := changes_between x ai h1
  obtain ⟨v,hv,iv,vj⟩ := changes_between x ij h2
  obtain ⟨w,hw,jw,_⟩ := changes_between x jz h3
  have uv : u ≠ v := ne_of_lt (ui.trans_le iv)
  have vw : v ≠ w := ne_of_lt (vj.trans_le jw)
  have uw : u ≠ w := ne_of_lt ((ui.trans ij).trans_le jw)
  have inc : ({u,v,w} : Finset (Fin n)) ⊆
      univ.filter (fun i => ∃ z : Fin n, z.val=i.val+1 ∧ x i ≠ x z) := by
    intro q h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have hc := card_le_card inc
  simpa [jumps,uv,vw,uw] using hc

lemma other (a b : Fin 2) (h : a ≠ b) : a = 1-b := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | decide

lemma classify {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 2) (hx : jumps x ≤ 2) :
    (∃ s : Fin 2, x = fun _ => s) ∨
      ∃ a b : Fin n, a < b ∧ x = block a b (x ⟨n-1,by omega⟩) := by
  classical
  let z : Fin n := ⟨n-1,by omega⟩
  let s := x z
  let T := univ.filter (fun i => x i ≠ s)
  by_cases ht : T.Nonempty
  · right
    let a := T.min' ht
    let j := T.max' ht
    have ha : a∈T := T.min'_mem ht
    have hj : j∈T := T.max'_mem ht
    have xj : x j ≠ s := (mem_filter.mp hj).2
    have jz : j < z := by
      have : j ≠ z := by intro e; exact xj (congrArg x e)
      have zv : z.val = n-1 := rfl
      omega
    let b : Fin n := ⟨j.val+1,by omega⟩
    have bv : b.val = j.val+1 := rfl
    have aj : a ≤ j := T.le_max' a ha
    refine ⟨a,b,by omega,?_⟩
    change x = block a b s
    funext i
    by_cases h : a ≤ i ∧ i < b
    · rw [block,if_pos h]
      apply other
      intro his
      have ai : a < i := lt_of_le_of_ne h.1 (by rintro rfl; exact (mem_filter.mp ha).2 his)
      have ij' : i ≤ j := by have := h.2; omega
      have ij : i < j := lt_of_le_of_ne ij' (by rintro rfl; exact xj his)
      have bad := incompatible x ai ij jz (by rw [his]; exact (mem_filter.mp ha).2)
        (by rw [his]; exact Ne.symm xj) xj
      omega
    · rw [block,if_neg h]; by_contra hi
      have mem : i∈T := mem_filter.mpr ⟨mem_univ _,hi⟩
      have lb := T.min'_le i mem
      have ub := T.le_max' i mem
      apply h
      exact ⟨lb,by change i.val < j.val+1; omega⟩
  · left
    refine ⟨s,?_⟩
    funext i
    by_contra hi
    exact ht ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

lemma jumps_constant (n : ℕ) (s : Fin 2) : jumps (fun _ : Fin n => s) = 0 := by simp [jumps]

lemma block_jumps {n : ℕ} (a b : Fin n) (s : Fin 2) : jumps (block a b s) ≤ 2 := by
  classical
  let cut : Finset ℕ := {a.val,b.val}
  let E := univ.filter (fun i : Fin n => ∃ j : Fin n, j.val=i.val+1 ∧ block a b s i ≠ block a b s j)
  have bound : E.card ≤ cut.card := by
    apply Finset.card_le_card_of_injOn (fun i => i.val+1)
    · intro i hi
      obtain ⟨j,step,ne⟩ := (Finset.mem_filter.mp hi).2
      change i.val+1 ∈ cut
      simp only [cut,mem_insert,mem_singleton]
      unfold block at ne
      by_cases h : a ≤ i ∧ i < b <;> by_cases g : a ≤ j ∧ j < b <;> simp [h,g] at ne <;> omega
    · intro i _ j _ eq; apply Fin.ext; exact Nat.add_right_cancel eq
  have two : cut.card ≤ 2 := by
    calc
      _ ≤ ({b.val} : Finset ℕ).card+1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  exact bound.trans two

lemma flip_ne (s : Fin 2) : 1-s ≠ s := by fin_cases s <;> decide

lemma block_last {n : ℕ} (hn : 0 < n) (a b : Fin n) (s : Fin 2) :
    block a b s ⟨n-1,by omega⟩ = s := by
  have p : ¬ (⟨n-1,by omega⟩ : Fin n) < b := by change ¬ n-1 < b.val; omega
  simp [block,p]

lemma block_nonconstant {n : ℕ} {a b : Fin n} (hab : a < b) (s c : Fin 2) :
    block a b s ≠ (fun _ => c) := by
  intro eq
  have h := congrFun eq a
  have h' := congrFun eq b
  simp [block,hab] at h h'
  exact flip_ne s (h.trans h'.symm)

lemma block_unique {n : ℕ} {a b u v : Fin n} (ab : a < b) (uv : u < v) (s c : Fin 2)
    (eq : block a b s = block u v c) : a=u ∧ b=v ∧ s=c := by
  have hn : 0 < n := by omega
  have sc := congrFun eq ⟨n-1,by omega⟩
  simp only [block_last hn] at sc
  subst c
  have mem (i : Fin n) : (a ≤ i ∧ i < b) ↔ (u ≤ i ∧ i < v) := by
    have e := congrFun eq i
    unfold block at e
    constructor
    · intro h; by_contra missing
      rw [if_pos h,if_neg missing] at e
      exact flip_ne s e
    · intro h; by_contra missing
      rw [if_neg missing,if_pos h] at e
      exact flip_ne s e.symm
  have ma := (mem a).mp ⟨le_rfl,ab⟩
  have mu := (mem u).mpr ⟨le_rfl,uv⟩
  have same : a=u := le_antisymm mu.1 ma.1
  subst u
  have last : b=v := by
    apply le_antisymm
    · by_contra! vb; exact (lt_irrefl v) ((mem v).mp ⟨uv.le,vb⟩).2
    · by_contra! bv; exact (lt_irrefl b) ((mem b).mpr ⟨ab.le,bv⟩).2
  exact ⟨rfl,last,rfl⟩

end HammingIntervals

namespace HammingIntervals
open Finset OMA.S_mo_491521

def bitWeight (b : Fin 2) : ℤ := if b=0 then 0 else 1
def increment (b : Fin 2) : ℤ := if b=0 then 1 else -1
def weight {n : ℕ} (y : Fin n → Fin 2) : ℤ := ∑ i, bitWeight (y i)

def walk {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) : ℤ :=
  ∑ h ∈ range k, increment (y ⟨h%n,Nat.mod_lt _ hn⟩)

lemma dist_sum {n : ℕ} (x y : Fin n → Fin 2) :
    (hammingDist x y : ℤ) = ∑ i, (if x i ≠ y i then (1:ℤ) else 0) := by
  classical
  unfold hammingDist
  rw [Finset.card_filter]
  push_cast
  rfl

lemma zero_weight {n : ℕ} (y : Fin n → Fin 2) :
    (hammingDist (fun _=>0) y : ℤ) = weight y := by
  rw [dist_sum]; unfold weight; apply sum_congr rfl
  intro i _
  generalize y i=b
  fin_cases b <;> decide

lemma walk_step {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) :
    walk hn y (k+1) = walk hn y k+1 ∨ walk hn y k = walk hn y (k+1)+1 := by
  rw [walk, sum_range_succ]
  change walk hn y k + _ = _ ∨ _ = walk hn y k + _ + 1
  unfold increment
  split_ifs <;> omega

lemma prefix_formula {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) (hk : k≤n) :
    walk hn y k = ∑ i : Fin n, if i.val<k then increment (y i) else 0 := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have kn : k<n := by omega
    let j : Fin n := ⟨k,kn⟩
    have one : (∑ i : Fin n, if i=j then increment (y j) else 0) = increment (y j) := by simp
    have eq (i : Fin n) :
        (if i.val<k+1 then increment (y i) else 0) =
         (if i.val<k then increment (y i) else 0) + (if i=j then increment (y j) else 0) := by
      by_cases same : i=j
      · subst i; simp [j]
      · have val : i.val≠k := by intro e; apply same; exact Fin.ext e
        by_cases hi : i.val<k
        · simp [hi,show i.val<k+1 by omega,same]
        · simp [hi,show ¬ i.val<k+1 by omega,same]
    simp_rw [eq]
    rw [sum_add_distrib,one,←ih kn.le]
    unfold walk
    rw [sum_range_succ]
    simp [Nat.mod_eq_of_lt kn,j]

lemma net_weight {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) :
    walk hn y n = (n:ℤ)-2*weight y := by
  rw [prefix_formula hn y n le_rfl]
  simp only [Fin.is_lt,if_true]
  have val (i : Fin n) : increment (y i) = 1-2*bitWeight (y i) := by
    generalize y i=b; fin_cases b <;> decide
  simp_rw [val]
  simp [weight,sum_sub_distrib,←mul_sum]

lemma walk_period {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (k : ℕ) :
    walk hn y (k+n) = walk hn y k + ((n:ℤ)-2*weight y) := by
  rw [←net_weight hn y, Nat.add_comm k n]
  unfold walk
  rw [sum_range_add,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 2
  apply Fin.ext
  simp

lemma block_distance {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) {a b : Fin n} (hab : a≤b) :
    (hammingDist (block a b 0) y : ℤ) = weight y + (walk hn y b.val-walk hn y a.val) := by
  rw [dist_sum, prefix_formula hn y _ b.isLt.le,prefix_formula hn y _ a.isLt.le]
  unfold weight
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi

  by_cases ia : i < a
  · have ib : i<b := ia.trans_le hab
    simp only [block,not_le_of_gt ia,false_and,if_false,show i.val<a.val from ia,show i.val<b.val from ib,if_true,sub_self,add_zero]
    generalize y i=z; fin_cases z <;> decide
  · have ai := le_of_not_gt ia
    by_cases ib : i<b
    · simp only [block,ai,ib,true_and,if_true,sub_zero,show i.val<b.val from ib,show ¬ i.val<a.val from ia,if_false]
      generalize y i=z; fin_cases z <;> decide
    · simp only [block,ib,and_false,if_false,show ¬ i.val<a.val from ia,show ¬ i.val<b.val from ib,sub_self,add_zero]
      generalize y i=z; fin_cases z <;> decide

def orderedArc {n : ℕ} (a b : Fin n) : Fin n → Fin 2 :=
  if a≤b then block a b 0 else block b a 1

lemma complementary_blocks {n : ℕ} (a b : Fin n) (y : Fin n → Fin 2) :
    (hammingDist (block a b 0) y : ℤ) + hammingDist (block a b 1) y = n := by
  rw [dist_sum,dist_sum,←sum_add_distrib]
  have one (i : Fin n) :
      (if block a b 0 i ≠ y i then (1:ℤ) else 0) + (if block a b 1 i ≠ y i then 1 else 0) = 1 := by
    unfold block; by_cases p : a ≤ i ∧ i < b <;> simp [p] <;>
      generalize y i=z <;> fin_cases z <;> decide
  simp_rw [one]; simp

lemma arc_distance {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (a : Fin n) (j : ℕ) (hj : j<n) :
    let b : Fin n := ⟨(a.val+j)%n,Nat.mod_lt _ hn⟩
    (hammingDist (orderedArc a b) y : ℤ) = weight y + (walk hn y (a.val+j)-walk hn y a.val) := by
  dsimp only
  let b : Fin n := ⟨(a.val+j)%n,Nat.mod_lt _ hn⟩
  change (hammingDist (orderedArc a b) y : ℤ) = _
  by_cases short : a.val+j<n
  · have eq : b.val=a.val+j := Nat.mod_eq_of_lt short
    have le : a≤b := by change a.val≤b.val; omega
    rw [orderedArc,if_pos le,block_distance hn y le,eq]
  · have eq : b.val+n=a.val+j := by
      change ((a.val+j)%n)+n = _
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have lt : b<a := by change b.val<a.val; omega
    have A := complementary_blocks b a y
    rw [block_distance hn y lt.le] at A
    rw [orderedArc,if_neg (not_le_of_gt lt),←eq,walk_period]
    omega

end HammingIntervals

namespace HammingIntervals

/-- The cost of a visit to the open strip of integer heights. -/
def central (a b z : ℤ) : ℤ := if a < z ∧ z < b then 1 else 0

/-- Doubled cumulative edge cost, saturated at either side of the strip. -/
def potential (a b z : ℤ) : ℤ :=
  if z ≤ a then 0 else if b ≤ z then 2*(b-a)-2 else 2*(z-a)-1

theorem potential_step {a b x y : ℤ} (hab : a+2 ≤ b)
    (h : y = x+1 ∨ x = y+1) :
    |potential a b y - potential a b x| = central a b x + central a b y := by
  simp only [potential,central,abs_eq_max_neg,max_def]
  split_ifs <;> omega

def variation (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.range n, |f (i+1)-f i|

theorem variation_succ (f : ℕ → ℤ) (i : ℕ) :
    variation f (i+1) = variation f i + |f (i+1)-f i| := Finset.sum_range_succ ..

def visits (a b : ℤ) (W : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.range n, central a b (W i)

theorem variation_eq {a b : ℤ} (W : ℕ → ℤ) (n : ℕ) (hab : a+2 ≤ b)
    (h : ∀ i<n, W (i+1) = W i+1 ∨ W i = W (i+1)+1) :
    variation (fun i=> potential a b (W i)) n =
      2*visits a b W n + central a b (W n)-central a b (W 0) := by
  induction n with
  | zero => simp [variation,visits]
  | succ n ih =>
    rw [variation_succ,ih (fun i hi=>h i (by omega)),potential_step hab (h n (by omega))]
    simp only [visits, Finset.sum_range_succ]
    ring

theorem variation_segment (f : ℕ → ℤ) {i j : ℕ} (h : i≤j) :
    f j-f i ≤ variation f j-variation f i ∧
    f i-f j ≤ variation f j-variation f i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [variation_succ]
    have p := le_abs_self (f (j+1)-f j)
    have q := neg_le_abs (f (j+1)-f j)
    omega

/-- Equality for a path via its lower saturation level forces a single descent and ascent. -/
theorem lower_shape (f : ℕ → ℤ) {n r : ℕ} (hr : r≤n) (hit : f r=0)
    (bound : variation f n ≤ f 0 + f n) :
    (∀ (i j : ℕ), i ≤ j → j ≤ r → f j ≤ f i) ∧
    (∀ (i j : ℕ), r ≤ i → i ≤ j → j ≤ n → f i ≤ f j) := by
  have z : variation f 0=0 := by simp [variation]
  constructor
  · intro i j hij hjr
    have a := variation_segment f (Nat.zero_le i)
    have b := variation_segment f hij
    have c := variation_segment f hjr
    have d := variation_segment f hr
    omega
  · intro i j hri hij hjn
    have a := variation_segment f (Nat.zero_le r)
    have b := variation_segment f hri
    have c := variation_segment f hij
    have d := variation_segment f hjn
    omega

/-- A lower exit costs at least the distance from each endpoint to the exit. -/
theorem lower_visit_bound {a b : ℤ} (W : ℕ → ℤ) {n r : ℕ} (hab : a+2≤b)
    (hs : ∀ i<n, W (i+1)=W i+1 ∨ W i=W (i+1)+1)
    (h₀ : a<W 0 ∧ W 0<b) (hn : a<W n ∧ W n<b) (hr : r≤n) (hit : W r≤a) :
    W 0+W n-2*a-1 ≤ visits a b W n := by
  let f := fun i => potential a b (W i)
  have A := variation_segment f (Nat.zero_le r)
  have B := variation_segment f hr
  have eq : variation f n=2*visits a b W n := by
    simpa [f,central,h₀,hn] using variation_eq W n hab hs
  have vr : f r=0 := by simp [f,potential,hit]
  have v₀ : f 0=2*(W 0-a)-1 := by simp [f,potential,not_le.mpr h₀.1,not_le.mpr h₀.2]
  have vn : f n=2*(W n-a)-1 := by simp [f,potential,not_le.mpr hn.1,not_le.mpr hn.2]
  have z : variation f 0=0 := by simp [variation]
  omega

end HammingIntervals
namespace HammingIntervals

private theorem potential_lt_of_inside {a b x y : ℤ} (h : a<x ∧ x<b) (hy : y<x) :
    potential a b y < potential a b x := by
  unfold potential
  split_ifs <;> omega

/-- Every internal peak of a minimally costly lower-exiting path lies at or below the
lower strip boundary. The two terminal steps join to a strict peak at the cyclic root. -/
theorem lower_exit_profile {a b : ℤ} (W : ℕ → ℤ) {n r : ℕ} (hab : a+2 ≤ b)
    (hs : ∀ i<n, W (i+1)=W i+1 ∨ W i=W (i+1)+1)
    (h₀ : a<W 0 ∧ W 0<b) (hn : a<W n ∧ W n<b) (hr : r≤n) (hit : W r≤a)
    (bound : visits a b W n ≤ W 0+W n-2*a-1) :
    W 1 < W 0 ∧ W (n-1) < W n ∧
      ∀ j : ℕ, 0 < j → j < n → W (j-1)<W j → W (j+1)<W j → W j ≤ a := by
  let f := fun i => potential a b (W i)
  have eq : variation f n=2*visits a b W n := by
    simpa [f,central,h₀,hn] using variation_eq W n hab hs
  have vr : f r=0 := by simp [f,potential,hit]
  have v₀ : f 0=2*(W 0-a)-1 := by simp [f,potential,not_le.mpr h₀.1,not_le.mpr h₀.2]
  have vn : f n=2*(W n-a)-1 := by simp [f,potential,not_le.mpr hn.1,not_le.mpr hn.2]
  obtain ⟨down,up⟩ := lower_shape f hr vr (by omega)
  have hr₀ : 0<r := by
    by_contra! h
    have e : r=0 := by omega
    rw [e] at hit
    omega
  have hrn : r<n := by
    by_contra! h
    have e : r=n := by omega
    rw [e] at hit
    omega
  have top (i : ℕ) (hi : i≤n) : W i<b := by
    by_contra! h
    have F : f i=2*(b-a)-2 := by simp [f,potential,show ¬ W i≤a by omega,h]
    by_cases hir : i≤r
    · have := down 0 i (Nat.zero_le _) hir
      omega
    · have := up i n (by omega) hi le_rfl
      omega
  refine ⟨?_,?_,?_⟩
  · have down₀ := down 0 1 (by omega) (by omega)
    have step := hs 0 (by omega)
    simp only [zero_add] at step
    by_contra! h
    have s : W 0 < W 1 := by omega
    have bad := potential_lt_of_inside (a:=a) (b:=b) (x:=W 1)
      ⟨by omega,top 1 (by omega)⟩ s
    change potential a b (W 1) ≤ potential a b (W 0) at down₀
    omega
  · have upn := up (n-1) n (by omega) (by omega) (by omega)
    have step := hs (n-1) (by omega)
    rw [show n-1+1=n by omega] at step
    by_contra! h
    have s : W n < W (n-1) := by omega
    have bad := potential_lt_of_inside (a:=a) (b:=b) (x:=W (n-1))
      ⟨by omega,top (n-1) (by omega)⟩ s
    change potential a b (W (n-1)) ≤ potential a b (W n) at upn
    omega
  · intro j hj hjn left right
    by_contra! h
    have ctr := And.intro h (top j (by omega))
    by_cases hjr : j≤r
    · have one := down (j-1) j (by omega) hjr
      exact (potential_lt_of_inside ctr left).not_ge one
    · have one := up j (j+1) (by omega) (by omega) (by omega)
      exact (potential_lt_of_inside ctr right).not_ge one

theorem visits_reflect (a b : ℤ) (W : ℕ → ℤ) (n : ℕ) :
    visits (-b) (-a) (fun i=>-W i) n=visits a b W n := by
  unfold visits
  apply Finset.sum_congr rfl
  intro i _
  simp [central,and_comm]

theorem upper_visit_bound {a b : ℤ} (W : ℕ → ℤ) {n r : ℕ} (hab : a+2≤b)
    (hs : ∀ i<n, W (i+1)=W i+1 ∨ W i=W (i+1)+1)
    (h₀ : a<W 0 ∧ W 0<b) (hn : a<W n ∧ W n<b) (hr : r≤n) (hit : b≤W r) :
    2*b-W 0-W n-1 ≤ visits a b W n := by
  have h := lower_visit_bound (a:=-b) (b:=-a) (fun i => -W i) (by omega)
    (fun i (h:i<n) => by rcases hs i h with h|h <;> omega)
    (by simpa [and_comm] using h₀) (by simpa [and_comm] using hn) hr (by omega)
  rw [visits_reflect] at h
  omega

theorem upper_exit_profile {a b : ℤ} (W : ℕ → ℤ) {n r : ℕ} (hab : a+2≤b)
    (hs : ∀ i<n, W (i+1)=W i+1 ∨ W i=W (i+1)+1)
    (h₀ : a<W 0 ∧ W 0<b) (hn : a<W n ∧ W n<b) (hr : r≤n) (hit : b≤W r)
    (bound : visits a b W n ≤ 2*b-W 0-W n-1) :
    W 0 < W 1 ∧ W n < W (n-1) ∧
      ∀ j : ℕ, 0 < j → j < n → W j<W (j-1) → W j<W (j+1) → b ≤ W j := by
  have h := lower_exit_profile (a:=-b) (b:=-a) (fun i => -W i) (by omega)
    (fun i (h:i<n) => by rcases hs i h with h|h <;> omega)
    (by simpa [and_comm] using h₀) (by simpa [and_comm] using hn) hr (by omega)
    (by rw [visits_reflect]; omega)
  simpa using h

end HammingIntervals
namespace HammingIntervals

/-- This property of a lifted cyclic path singles out at most one vertex of a period. -/
def dominantPeak (W : ℕ → ℤ) (n i : ℕ) : Prop :=
  W (i+1) < W i ∧ W (i+n-1) < W (i+n) ∧
    ∀ j, i < j → j < i+n → W (j-1) < W j → W (j+1) < W j →
      W j < W i ∧ W j < W (i+n)

theorem dominantPeak_unique {W : ℕ → ℤ} {n i j : ℕ} {t : ℤ}
    (period : ∀ k, W (k+n) = W k+t) (hi : i<n) (hj : j<n)
    (pi : dominantPeak W n i) (pj : dominantPeak W n j) : i=j := by
  suffices h : ∀ i j, i<n → j<n → dominantPeak W n i → dominantPeak W n j → ¬ i<j by
    have a := h i j hi hj pi pj
    have b := h j i hj hi pj pi
    omega
  intro i j hi hj pi pj hij
  obtain ⟨rightI,leftI,middleI⟩ := pi
  obtain ⟨rightJ,leftJ,middleJ⟩ := pj
  have beforeJ := period (j-1)
  rw [show j-1+n=j+n-1 by omega] at beforeJ
  have afterI := period (i+1)
  rw [show i+1+n=i+n+1 by omega] at afterI
  have A := middleI j hij (by omega) (by have := period j; omega) rightJ
  have B := middleJ (i+n) (by omega) (by omega) leftI (by have := period i; omega)
  omega

def rootVisits (W : ℕ → ℤ) (n : ℕ) (t l : ℤ) (i : ℕ) :=
  visits (W i-l) (W i+t+l) (fun j=>W (i+j)) n

theorem lower_dominant {W : ℕ → ℤ} {n : ℕ} {t l : ℤ}
    (period : ∀ k, W (k+n) = W k+t)
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (ht : 0≤t) (hl : 1≤l) (i r : ℕ) (hr : r≤n)
    (hit : W (i+r)≤W i-l) (low : rootVisits W n t l i ≤ t+2*l-1) :
    dominantPeak W n i := by
  have rot (j : ℕ) (_ : j<n) : W (i+(j+1))=W (i+j)+1 ∨ W (i+j)=W (i+(j+1))+1 := by
    simpa [Nat.add_assoc] using steps (i+j)
  have hn := period i
  obtain ⟨front,back,others⟩ := lower_exit_profile
    (a:=W i-l) (b:=W i+t+l) (fun j=>W (i+j)) (by omega) rot
    (by simp; omega) (by omega) hr hit (by simpa [rootVisits] using (show rootVisits W n t l i ≤ W i+W (i+n)-2*(W i-l)-1 by omega))
  have nr : 0<n := by
    by_contra! h
    have e : r=0 := by omega
    simp [e] at hit
    omega
  refine ⟨by simpa using front, ?_, ?_⟩
  · simpa [show i+(n-1)=i+n-1 by omega] using back
  · intro j hij hjn before after
    have d : i+(j-i)=j := by omega
    have p : i+(j-i-1)=j-1 := by omega
    have s : i+(j-i+1)=j+1 := by omega
    have e := others (j-i) (by omega) (by omega) (by simpa [d,p] using before) (by simpa [d,s] using after)
    rw [d] at e
    omega

theorem upper_dominant {W : ℕ → ℤ} {n : ℕ} {t l : ℤ}
    (period : ∀ k, W (k+n) = W k+t)
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (ht : 0≤t) (hl : 1≤l) (i r : ℕ) (hr : r≤n)
    (hit : W i+t+l≤W (i+r)) (low : rootVisits W n t l i ≤ t+2*l-1) :
    dominantPeak (fun j=>-W j) n i := by
  have rot (j : ℕ) (_ : j<n) : W (i+(j+1))=W (i+j)+1 ∨ W (i+j)=W (i+(j+1))+1 := by
    simpa [Nat.add_assoc] using steps (i+j)
  have hn := period i
  obtain ⟨front,back,others⟩ := upper_exit_profile
    (a:=W i-l) (b:=W i+t+l) (fun j=>W (i+j)) (by omega) rot
    (by simp; omega) (by omega) hr hit (by simpa [rootVisits] using (show rootVisits W n t l i ≤ 2*(W i+t+l)-W i-W (i+n)-1 by omega))
  have nr : 0<n := by
    by_contra! h
    have e : r=0 := by omega
    simp [e] at hit
    omega
  unfold dominantPeak
  simp only [neg_lt_neg_iff]
  refine ⟨by simpa using front, ?_, ?_⟩
  · simpa [show i+(n-1)=i+n-1 by omega] using back
  · intro j hij hjn before after
    have d : i+(j-i)=j := by omega
    have p : i+(j-i-1)=j-1 := by omega
    have s : i+(j-i+1)=j+1 := by omega
    have e := others (j-i) (by omega) (by omega) (by simpa [d,p] using before) (by simpa [d,s] using after)
    rw [d] at e
    omega

end HammingIntervals
namespace HammingIntervals

/-- Interior levels crossed by a walk from at or below the lower boundary to at or
above the upper boundary. This includes adjacent boundaries, hence an empty strip. -/
theorem crossing_visits {a b : ℤ} (W : ℕ → ℤ) (n : ℕ) (hab : a+1≤b)
    (steps : ∀ i<n, W (i+1)=W i+1 ∨ W i=W (i+1)+1)
    (start : W 0≤a) (finish : b≤W n) :
    b-a-1 ≤ visits a b W n := by
  by_cases wide : a+2≤b
  · let f := fun i=>potential a b (W i)
    have V := variation_eq W n wide steps
    have lo : central a b (W 0)=0 := by simp [central,not_lt.mpr start]
    have hi : central a b (W n)=0 := by simp [central,not_lt.mpr finish]
    rw [lo,hi,add_zero,sub_zero] at V
    have f₀ : f 0=0 := by simp [f,potential,start]
    have fn : f n=2*(b-a)-2 := by simp [f,potential,show ¬W n≤a by omega,finish]
    have h := (variation_segment f (Nat.zero_le n)).1
    have z : variation f 0=0 := by simp [variation]
    change variation f n=2*visits a b W n at V
    omega
  · have h : 0 ≤ visits a b W n := by
      unfold visits
      apply Finset.sum_nonneg
      intro i _
      unfold central
      split <;> omega
    omega

end HammingIntervals

namespace HammingIntervals
open Finset

/-- Each subthreshold root saves at most one visit and is a dominant peak or valley. -/
theorem classify_deficient {W : ℕ → ℤ} {n : ℕ} {t l : ℤ}
    (period : ∀ k, W (k+n) = W k+t)
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (ht : 0≤t) (hl : 1≤l) (hn : t+2*l≤n) (i : ℕ)
    (bad : rootVisits W n t l i < t+2*l) :
    t+2*l-1 ≤ rootVisits W n t l i ∧
      (dominantPeak W n i ∨ dominantPeak (fun j=>-W j) n i) := by
  have rot (j : ℕ) (_ : j<n) : W (i+(j+1))=W (i+j)+1 ∨ W (i+j)=W (i+(j+1))+1 := by
    simpa [Nat.add_assoc] using steps (i+j)
  have endValue := period i
  by_cases low : ∃ r<n, W (i+r) ≤ W i-l
  · obtain ⟨r,hr,low⟩ := low
    have B := lower_visit_bound (a:=W i-l) (b:=W i+t+l) (fun j=>W (i+j)) (by omega) rot
      (by simp; omega) (by omega) (le_of_lt hr) low
    simp only [Nat.add_zero] at B
    exact ⟨by change t+2*l-1 ≤ visits _ _ _ _; omega,
      Or.inl (lower_dominant period steps ht hl i r (le_of_lt hr) low (by omega))⟩
  by_cases high : ∃ r<n, W i+t+l ≤ W (i+r)
  · obtain ⟨r,hr,high⟩ := high
    have B := upper_visit_bound (a:=W i-l) (b:=W i+t+l) (fun j=>W (i+j)) (by omega) rot
      (by simp; omega) (by omega) (le_of_lt hr) high
    simp only [Nat.add_zero] at B
    exact ⟨by change t+2*l-1 ≤ visits _ _ _ _; omega,
      Or.inr (upper_dominant period steps ht hl i r (le_of_lt hr) high (by omega))⟩
  have eq : rootVisits W n t l i = n := by
    unfold rootVisits visits
    calc
      _ = ∑ _j ∈ range n, (1:ℤ) := by
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        have a : W i-l<W (i+j) := lt_of_not_ge (fun H=>low ⟨j,hj,H⟩)
        have b : W (i+j)<W i+t+l := lt_of_not_ge (fun H=>high ⟨j,hj,H⟩)
        simp [central,a,b]
      _ = _ := by simp
  omega

/-- For any cyclic unit-step walk with nonnegative drift, the n rooted walks together
have at least n(t+2l)-2 central visits. The two possible deficits occur at its unique
dominant peak and its unique dominant valley. -/
theorem sum_root_visits {W : ℕ → ℤ} {n : ℕ} {t l : ℤ}
    (period : ∀ k, W (k+n) = W k+t)
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (ht : 0≤t) (hl : 1≤l) (hn : t+2*l≤n) :
    (n:ℤ)*(t+2*l)-2 ≤ ∑ i ∈ range n, rootVisits W n t l i := by
  classical
  let B := (range n).filter (fun i=>rootVisits W n t l i < t+2*l)
  let P := B.filter (dominantPeak W n)
  let Q := B.filter (fun i => ¬dominantPeak W n i)
  have sizeP : P.card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    obtain ⟨jj,pj⟩ := mem_filter.mp hj
    exact dominantPeak_unique period (mem_range.mp (mem_filter.mp ii).1)
      (mem_range.mp (mem_filter.mp jj).1) pi pj
  have sizeQ : Q.card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    obtain ⟨jj,pj⟩ := mem_filter.mp hj
    have vi := ((classify_deficient period steps ht hl hn i (mem_filter.mp ii).2).2.resolve_left pi)
    have vj := ((classify_deficient period steps ht hl hn j (mem_filter.mp jj).2).2.resolve_left pj)
    exact dominantPeak_unique (W:=fun k=>-W k) (t:=-t) (fun k=>by rw [period]; ring)
      (mem_range.mp (mem_filter.mp ii).1) (mem_range.mp (mem_filter.mp jj).1) vi vj
  have partition : P.card+Q.card=B.card := card_filter_add_card_filter_not ..
  have sizeB : (B.card:ℤ)≤2 := by omega
  have charge : ∀ i ∈ range n, t+2*l ≤ rootVisits W n t l i+(if i∈B then 1 else 0) := by
    intro i hi
    by_cases h : i∈B
    · rw [if_pos h]
      have bound := (classify_deficient period steps ht hl hn i (mem_filter.mp h).2).1
      omega
    · rw [if_neg h,add_zero]
      exact le_of_not_gt (fun g => h (mem_filter.mpr ⟨hi,g⟩))
  have H := sum_le_sum charge
  have cnt : (∑ i ∈ range n, (if i∈B then (1:ℤ) else 0))=B.card := by
    rw [← sum_filter]
    have s : (range n).filter (fun i=>i∈B)=B := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨(mem_filter.mp h).1,h⟩⟩
    rw [s]; simp
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,cnt] at H
  omega

end HammingIntervals

namespace HammingIntervals
open Finset

/-- Number of rooted substrings having strictly central Hamming distance under the prefix-sum
formula. Length zero is included once per root and length n is excluded. -/
def middleCount (W : ℕ → ℤ) (n : ℕ) (d w : ℤ) :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    if d < w+(W (i+j)-W i) ∧ w+(W (i+j)-W i) < (n:ℤ)-d then (1:ℤ) else 0

private theorem middleCount_eq (W : ℕ → ℤ) (n : ℕ) (d w : ℤ) :
    middleCount W n d w = ∑ i ∈ range n,
      visits (W i+d-w) (W i+(n:ℤ)-d-w) (fun j=>W (i+j)) n := by
  unfold middleCount visits
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  simp only [central]
  split_ifs <;> omega

theorem middle_small {W : ℕ → ℤ} {n : ℕ} {d w : ℤ}
    (period : ∀ k, W (k+n) = W k+((n:ℤ)-2*w))
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (hd : 2*d<(n:ℤ)) (hw : w≤d) :
    (n:ℤ)*((n:ℤ)-2*d-1) ≤ middleCount W n d w := by
  rw [middleCount_eq]
  have each (i : ℕ) (_ : i ∈ range n) :
      (n:ℤ)-2*d-1 ≤ visits (W i+d-w) (W i+(n:ℤ)-d-w) (fun j=>W (i+j)) n := by
    have P := period i
    have h := crossing_visits (a:=W i+d-w) (b:=W i+(n:ℤ)-d-w) (fun j=>W (i+j)) n
      (by omega) (fun j _=>by simpa [Nat.add_assoc] using steps (i+j))
      (by simp; omega) (by omega)
    omega
  have allH := sum_le_sum each
  simpa only [sum_const,card_range,nsmul_eq_mul] using allH

theorem middle_large {W : ℕ → ℤ} {n : ℕ} {d w : ℤ}
    (period : ∀ k, W (k+n) = W k+((n:ℤ)-2*w))
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (hd : 0≤d) (hw : d<w) (hw' : 2*w≤(n:ℤ)) :
    (n:ℤ)*((n:ℤ)-2*d)-2 ≤ middleCount W n d w := by
  let t : ℤ := (n:ℤ)-2*w
  let l := w-d
  have mass := sum_root_visits (t:=t) (l:=l) period steps (by dsimp [t]; omega)
    (by dsimp [l]; omega) (by dsimp [t,l]; omega)
  have eq : t+2*l=(n:ℤ)-2*d := by dsimp [t,l]; ring
  rw [eq] at mass
  rw [middleCount_eq]
  have heq (i : ℕ) : rootVisits W n t l i =
      visits (W i+d-w) (W i+(n:ℤ)-d-w) (fun j=>W (i+j)) n := by
    unfold rootVisits
    congr 1 <;> dsimp [t,l] <;> ring
  simpa only [heq] using mass

end HammingIntervals

namespace HammingIntervals
open Finset

def centralPairs {n : ℕ} (d : ℕ) (y : Fin n → Fin 2) : ℤ :=
  ∑ a : Fin n, ∑ b : Fin n,
    if d < hammingDist (orderedArc a b) y ∧ hammingDist (orderedArc a b) y + d < n
      then (1 : ℤ) else 0

lemma central_eq_middle {n : ℕ} (hn : 0<n) (d : ℕ) (y : Fin n → Fin 2) :
    middleCount (walk hn y) n d (weight y) = centralPairs d y := by
  classical
  let : NeZero n := ⟨by omega⟩
  let W := walk hn y
  let c := weight y
  let F (i j : ℕ) : ℤ := if (d : ℤ) < c+(W (i+j)-W i) ∧ c+(W (i+j)-W i)<(n:ℤ)-d then 1 else 0
  let G (a b : Fin n) : ℤ := if d < hammingDist (orderedArc a b) y ∧
      hammingDist (orderedArc a b) y + d < n then 1 else 0
  change (∑ i ∈ range n, ∑ j ∈ range n, F i j) = ∑ a : Fin n, ∑ b : Fin n, G a b
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl; intro a _
  rw [←Fin.sum_univ_eq_sum_range]
  have each (j : Fin n) : F a.val j.val = G a (a+j) := by
    have eq := arc_distance hn y a j.val j.isLt
    change (hammingDist (orderedArc a (a+j)) y : ℤ) = c + (W (a.val+j.val)-W a.val) at eq
    dsimp only [F,G]
    split_ifs <;> omega
  simp_rw [each]
  exact Equiv.sum_comp (Equiv.addLeft a) (G a)

lemma central_small {n d : ℕ} (hn : 2*d<n) (y : Fin n → Fin 2) (hw : weight y ≤ d) :
    (n:ℤ)*((n:ℤ)-2*d-1) ≤ centralPairs d y := by
  have pos : 0<n := by omega
  rw [←central_eq_middle pos]
  apply middle_small (walk_period pos y) (walk_step pos y) (by exact_mod_cast hn) hw

lemma central_large {n d : ℕ} (hn : 2*d<n) (y : Fin n → Fin 2)
    (hw : (d:ℤ)<weight y) (hl : 2*weight y≤n) :
    (n:ℤ)*((n:ℤ)-2*d)-2 ≤ centralPairs d y := by
  have pos : 0<n := by omega
  rw [←central_eq_middle pos]
  exact middle_large (walk_period pos y) (walk_step pos y) (by positivity) hw hl

end HammingIntervals

/-! Counting cyclic binary intervals and the two constant words in the variation-two Hamming ball. -/

namespace HammingCardinality

open Finset OMA.S_mo_491521

abbrev Word (n : ℕ) := Fin n → Fin 2
abbrev Pair (n : ℕ) := Fin n × Fin n

def slice {n : ℕ} (a b : Fin n) (s : Fin 2) : Word n :=
  fun i => if a ≤ i ∧ i < b then 1-s else s

/-- Indicator of the forward cyclic interval [a,b); coincident endpoints denote the empty interval. -/
def arc {n : ℕ} (p : Pair n) : Word n :=
  if p.1 ≤ p.2 then slice p.1 p.2 0 else slice p.2 p.1 1

def tagWord {n : ℕ} : Fin 2 ⊕ Pair n → Word n
  | .inl s => fun _ => s
  | .inr p => arc p

def valid {n : ℕ} : Fin 2 ⊕ Pair n → Prop
  | .inl _ => True
  | .inr p => p.1 ≠ p.2

/-- The only input from the classification of words with at most two jumps. -/
def Classification (n : ℕ) : Prop :=
  Set.BijOn (@tagWord n) {t | valid t} {x | jumps x ≤ 2}

lemma arc_ordered {n : ℕ} (a b : Fin n) : arc (a,b) = HammingIntervals.orderedArc a b := rfl

private lemma arc_forward {n : ℕ} {a b : Fin n} (h : a < b) :
    arc (a,b) = HammingIntervals.block a b 0 := if_pos h.le

private lemma arc_backward {n : ℕ} {a b : Fin n} (h : b < a) :
    arc (a,b) = HammingIntervals.block b a 1 := if_neg (not_le_of_gt h)

private lemma arc_nonconstant {n : ℕ} {a b : Fin n} (hab : a≠b) (s : Fin 2) :
    arc (a,b) ≠ fun _ => s := by
  rcases lt_or_gt_of_ne hab with h|h
  · rw [arc_forward h]; exact HammingIntervals.block_nonconstant h _ _
  · rw [arc_backward h]; exact HammingIntervals.block_nonconstant h _ _

private lemma arc_unique {n : ℕ} {a b u v : Fin n} (ab : a≠b) (uv : u≠v)
    (e : arc (a,b) = arc (u,v)) : (a,b) = (u,v) := by
  rcases lt_or_gt_of_ne ab with h|h <;> rcases lt_or_gt_of_ne uv with g|g
  · rw [arc_forward h,arc_forward g] at e
    obtain ⟨rfl,rfl,_⟩ := HammingIntervals.block_unique h g _ _ e
    rfl
  · rw [arc_forward h,arc_backward g] at e
    exact absurd (HammingIntervals.block_unique h g _ _ e).2.2 (by decide)
  · rw [arc_backward h,arc_forward g] at e
    exact absurd (HammingIntervals.block_unique h g _ _ e).2.2 (by decide)
  · rw [arc_backward h,arc_backward g] at e
    obtain ⟨rfl,rfl,_⟩ := HammingIntervals.block_unique h g _ _ e
    rfl

theorem classification {n : ℕ} (hn : 0<n) : Classification n := by
  refine ⟨?_,?_,?_⟩
  · rintro (s|⟨a,b⟩) ht
    · exact (HammingIntervals.jumps_constant n s).le.trans (by decide)
    · rcases lt_or_gt_of_ne (show a≠b from ht) with h|h
      · change jumps (arc (a,b)) ≤ 2; rw [arc_forward h]; apply HammingIntervals.block_jumps
      · change jumps (arc (a,b)) ≤ 2; rw [arc_backward h]; apply HammingIntervals.block_jumps
  · rintro (s|⟨a,b⟩) ht (t|⟨u,v⟩) hu eq
    · exact congrArg Sum.inl (congrFun eq ⟨0,hn⟩)
    · exact absurd eq.symm (arc_nonconstant hu s)
    · exact absurd eq (arc_nonconstant ht t)
    · exact congrArg Sum.inr (arc_unique ht hu eq)
  · intro x hx
    rcases HammingIntervals.classify hn x hx with ⟨s,rfl⟩ | ⟨a,b,ab,eq⟩
    · exact ⟨.inl s,trivial,rfl⟩
    · let q : Fin 2 := x ⟨n-1,by omega⟩
      change x = HammingIntervals.block a b q at eq
      have bits (s : Fin 2) : s=0 ∨ s=1 := by fin_cases s <;> decide
      rcases bits q with h|h <;> rw [h] at eq
      · exact ⟨.inr (a,b),ab.ne,(arc_forward ab).trans eq.symm⟩
      · exact ⟨.inr (b,a),ab.ne', (arc_backward ab).trans eq.symm⟩

def ones {n : ℕ} (y : Word n) : ℕ := hammingDist (fun _ => 0) y

private lemma zero_dist {n : ℕ} (y : Word n) : hammingDist (fun _ => 0) y = ones y := rfl

def central {n : ℕ} (d : ℕ) (y : Word n) (p : Pair n) : Prop :=
  d < hammingDist (arc p) y ∧ hammingDist (arc p) y < n-d

def centralCount {n : ℕ} (d : ℕ) (y : Word n) : ℕ :=
  (univ.filter (fun p : Pair n => d < hammingDist (arc p) y ∧ hammingDist (arc p) y < n-d)).card

private lemma complement_dist {n : ℕ} (x y : Word n) :
    hammingDist x y + hammingDist (fun i => 1 - x i) y = n := by
  have bits (a b : Fin 2) : 1-a ≠ b ↔ ¬ (a ≠ b) := by
    fin_cases a <;> fin_cases b <;> decide
  simp only [hammingDist, bits]
  simpa using card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ y i)

lemma arc_diag {n : ℕ} (a : Fin n) : arc (a,a) = fun _ => 0 := by
  ext i
  simp [arc, slice]

lemma arc_swap {n : ℕ} (p : Pair n) (hp : p.1 ≠ p.2) :
    arc p.swap = fun i => 1 - arc p i := by
  rcases p with ⟨a,b⟩
  funext i
  rcases lt_or_gt_of_ne hp with h | h
  · by_cases hi : a ≤ i ∧ i < b <;> simp [arc, slice, h.le, not_le.mpr h, hi]
  · by_cases hi : b ≤ i ∧ i < a <;> simp [arc, slice, h.le, not_le.mpr h, hi]

private lemma volume_split {n d : ℕ} (y : Word n) (hc : Classification n) :
    volume n 2 d y =
      (univ.filter (fun s : Fin 2 => hammingDist (fun _ => s) y ≤ d)).card +
      (univ.filter (fun p : Pair n => p.1 ≠ p.2 ∧ hammingDist (arc p) y ≤ d)).card := by
  classical
  let V := univ.filter (fun t : Fin 2 ⊕ Pair n => valid t ∧ hammingDist (tagWord t) y ≤ d)
  have eq : V.card = volume n 2 d y := by
    unfold volume
    apply card_nbij tagWord
    · intro t ht
      obtain ⟨hv, hd⟩ := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _, hc.1 hv, hd⟩
    · intro t ht u hu he
      exact hc.2.1 (mem_filter.mp ht).2.1 (mem_filter.mp hu).2.1 he
    · intro x hx
      obtain ⟨hj, hd⟩ := (mem_filter.mp hx).2
      obtain ⟨t,ht,rfl⟩ := hc.2.2 hj
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht, hd⟩, rfl⟩
  rw [← eq]
  calc V.card = ∑ t : Fin 2 ⊕ Pair n, if valid t ∧ hammingDist (tagWord t) y ≤ d then 1 else 0 :=
          card_filter _ _
       _ = _ := by
         rw [Fintype.sum_sum_type]
         simp only [valid,tagWord,true_and,card_filter]
         congr 1
         apply sum_congr rfl
         intro i hi
         split
         · exact if_pos (by assumption)
         · exact if_neg (by assumption)

private def closePairs {n : ℕ} (d : ℕ) (y : Word n) :=
  univ.filter (fun p : Pair n => p.1 ≠ p.2 ∧ hammingDist (arc p) y ≤ d)

private def farPairs {n : ℕ} (d : ℕ) (y : Word n) :=
  univ.filter (fun p : Pair n => p.1 ≠ p.2 ∧ n-d ≤ hammingDist (arc p) y)

private lemma far_eq_close {n d : ℕ} (y : Word n) :
    (farPairs d y).card = (closePairs d y).card := by
  apply card_equiv (Equiv.prodComm (Fin n) (Fin n))
  rintro ⟨a,b⟩
  change _ ↔ (b,a) ∈ closePairs d y
  simp only [farPairs, closePairs, mem_filter, mem_univ, true_and]
  by_cases h : a = b
  · simp [h]
  · have hs := arc_swap (a,b) h
    have hd := complement_dist (arc (a,b)) y
    rw [← hs] at hd
    change hammingDist (arc (a,b)) y + hammingDist (arc (b,a)) y = n at hd
    simpa only [h, Ne.symm h, ne_eq, not_false_eq_true, true_and] using
      (show n-d ≤ hammingDist (arc (a,b)) y ↔ hammingDist (arc (b,a)) y ≤ d by omega)

private lemma diag_card (n : ℕ) : (univ.filter (fun p : Pair n => p.1=p.2)).card = n := by
  apply Eq.trans (b := (univ : Finset (Fin n)).card)
  · apply card_nbij Prod.fst
    · simp
    · rintro ⟨a,b⟩ h ⟨c,e⟩ g eq
      have ab : a=b := (mem_filter.mp h).2
      have ce : c=e := (mem_filter.mp g).2
      change a=c at eq
      subst b e c
      rfl
    · intro a _
      exact ⟨(a,a),by simp,rfl⟩
  · simp

private lemma dist_constants {n : ℕ} (y : Word n) :
    ones y + hammingDist (fun _ => 1) y = n := by
  simpa [ones] using complement_dist (fun _ => 0) y

private lemma constants_in_ball {n d : ℕ} (hd : 2*d<n) (y : Word n) (hw : 2*ones y ≤ n) :
    (univ.filter (fun s : Fin 2 => hammingDist (fun _ => s) y ≤ d)).card =
      if ones y ≤ d then 1 else 0 := by
  have h := dist_constants y
  have h1 : ¬ hammingDist (fun _ => 1) y ≤ d := by omega
  rw [card_filter, Fin.sum_univ_two]
  by_cases hw' : ones y ≤ d <;> simp [zero_dist,h1,hw']

private lemma partition {n d : ℕ} (hd : 2*d<n) (y : Word n) :
    (closePairs d y).card + (farPairs d y).card + centralCount d y +
      (if d < ones y ∧ ones y < n-d then 0 else n) = n*n := by
  classical
  let M := univ.filter (fun p : Pair n => p.1=p.2 ∧ ¬ (d < ones y ∧ ones y < n-d))
  have eqM : M.card = if d < ones y ∧ ones y < n-d then 0 else n := by
    by_cases hw : d < ones y ∧ ones y < n-d
    · simp [M,hw]
    · simpa [M, hw] using diag_card n
  rw [← eqM]
  have all :
      (closePairs d y).card + (farPairs d y).card + centralCount d y + M.card =
          ∑ _ : Pair n, 1 := by
    simp only [closePairs, farPairs, centralCount, M, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨a,b⟩ _
    by_cases h : a = b
    · subst b
      simp only [ne_eq, not_true_eq_false, false_and, true_and, arc_diag, zero_dist, if_false, zero_add]
      by_cases hw : d < ones y ∧ ones y < n-d <;> simp [hw]
    · simp only [h, false_and, if_false, add_zero]
      split_ifs <;> omega
  simpa [Pair] using all

/-- Transfer of the two rooted-walk lower bounds, including all n zero-length arcs. -/
theorem upper_of_central {n d : ℕ} (hd : 2*d<n) (y : Word n) (hw : 2*ones y ≤ n)
    (hc : Classification n)
    (hcross : ones y ≤ d → n*(n-2*d-1) ≤ centralCount d y)
    (hmid : d < ones y → n*(n-2*d)-2 ≤ centralCount d y) :
    volume n 2 d y ≤ 1+n*d := by
  have hp := partition hd y
  rw [far_eq_close] at hp
  have hv := volume_split y (d := d) hc
  rw [constants_in_ball hd y hw] at hv
  change volume n 2 d y = (if ones y ≤ d then 1 else 0) + (closePairs d y).card at hv
  by_cases h : ones y ≤ d
  · have hx : ¬(d < ones y ∧ ones y < n-d) := by omega
    rw [if_neg hx] at hp
    rw [if_pos h] at hv
    have hs : n-2*d-1+1+2*d = n := by omega
    have he : n*(n-2*d-1) + n + 2*(n*d) = n*n := by
      calc _ = n*(n-2*d-1+1+2*d) := by ring
           _ = _ := by rw [hs]
    have hr := hcross h
    omega
  · have hx : d < ones y ∧ ones y < n-d := by omega
    rw [if_pos hx] at hp
    rw [if_neg h] at hv
    have hs : n-2*d+2*d = n := by omega
    have he : n*(n-2*d) + 2*(n*d) = n*n := by
      calc _ = n*(n-2*d+2*d) := by ring
           _ = _ := by rw [hs]
    have hr := hmid hx.1
    omega

private theorem card_by_root {n : ℕ} (hn : 0<n) (P : Pair n → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ a : Fin n, (univ.filter (fun j : Fin n => P (a,a+j))).card := by
  let : NeZero n := ⟨by omega⟩
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [card_filter]
  symm
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro j
  rfl

theorem centralCount_rooted {n d : ℕ} (hn : 0<n) (y : Word n) :
    centralCount d y = ∑ a : Fin n, (univ.filter (fun j : Fin n =>
      d < hammingDist (arc (a,a+j)) y ∧ hammingDist (arc (a,a+j)) y < n-d)).card :=
  card_by_root hn _

/-- The ordered endpoint count is precisely the rooted walk count over lengths 0,…,n−1. -/
theorem centralCount_walk {n d : ℕ} (hn : 0<n) (hd : d≤n) (y : Word n) :
    centralCount d y = ∑ a : Fin n, (univ.filter (fun j : Fin n =>
      let distance := HammingIntervals.weight y +
        (HammingIntervals.walk hn y (a.val+j.val) - HammingIntervals.walk hn y a.val)
      (d:ℤ) < distance ∧ distance < (n:ℤ)-d)).card := by
  rw [centralCount_rooted hn]
  apply sum_congr rfl
  intro a _
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  have h := HammingIntervals.arc_distance hn y a j.val j.isLt
  change (hammingDist (arc (a,a+j)) y : ℤ) = _ at h
  rw [← h]
  omega

private lemma one_root_dist {n : ℕ} (hn : 0<n) (a j : Fin n) :
    hammingDist (arc (a,a+j)) (fun _ => 1) = n-j.val := by
  have h := HammingIntervals.arc_distance hn (fun _ => 1) a j.val j.isLt
  change (hammingDist (arc (a,a+j)) (fun _=>1) : ℤ) = _ at h
  simp [HammingIntervals.weight,HammingIntervals.bitWeight,HammingIntervals.walk,
    HammingIntervals.increment] at h
  omega

private lemma lengths_in_ball {n d : ℕ} (hd : d≤n) :
    (univ.filter (fun j : Fin n => n-j.val ≤ d)).card = d := by
  calc _ = (Ico (n-d) n).card := by
           apply card_nbij Fin.val
           · intro j hj
             have near := (mem_filter.mp hj).2
             exact mem_Ico.mpr ⟨by omega,j.isLt⟩
           · intro a _ b _ eq; exact Fin.ext eq
           · intro b hb
             obtain ⟨lb,ub⟩ := mem_Ico.mp hb
             exact ⟨⟨b,ub⟩,mem_filter.mpr ⟨mem_univ _,by change n-b ≤ d; omega⟩,rfl⟩
       _ = d := by rw [Nat.card_Ico]; omega

/-- Exact constant-center volume for every radius strictly below half the word length. -/
theorem volume_one {n d : ℕ} (hd : 2*d<n) : volume n 2 d (fun _=>1) = 1+n*d := by
  have hn : 0<n := by omega
  let : NeZero n := ⟨by omega⟩
  have z : hammingDist (fun _ : Fin n=> (0:Fin 2)) (fun _=>1) = n := by simp [hammingDist]
  have constants : (univ.filter (fun s : Fin 2 => hammingDist (fun _ : Fin n=>s) (fun _=>1) ≤ d)).card=1 := by
    rw [card_filter, Fin.sum_univ_two]
    simp [z,show ¬n≤d by omega]
  rw [volume_split _ (classification hn), constants, card_by_root hn]
  have each (a : Fin n) : (univ.filter (fun j : Fin n =>
      a ≠ a+j ∧ hammingDist (arc (a,a+j)) (fun _=>1) ≤ d)).card=d := by
    apply Eq.trans (b:=(univ.filter (fun j:Fin n => n-j.val≤d)).card) _ (lengths_in_ball (by omega))
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,one_root_dist hn]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      intro same
      have zero : j=0 := by
        apply add_left_cancel (a:=a)
        simpa using same.symm
      subst j
      simp at h
      omega
  change 1 + (∑ a : Fin n, (univ.filter (fun j : Fin n =>
      a ≠ a+j ∧ hammingDist (arc (a,a+j)) (fun _=>1) ≤ d)).card) = _
  simp_rw [each]
  simp

/-- Bitwise complementation of the center preserves the volume. -/
theorem volume_flip {n k d : ℕ} (y : Word n) :
    volume n k d y = volume n k d (fun i=>1-y i) := by
  let F : Word n ≃ Word n := ⟨fun x i=>1-x i,fun x i=>1-x i,
    fun x=>by funext i; change 1-(1-x i)=x i; abel,
    fun x=>by funext i; change 1-(1-x i)=x i; abel⟩
  unfold volume
  apply card_equiv F
  intro x
  have ds : hammingDist (F x) (F y)=hammingDist x y :=
    hammingDist_comp (fun _ b => 1-b) (fun _ a b h => sub_right_injective h)
  have jp : jumps (F x)=jumps x := by
    unfold jumps
    change (univ.filter (fun i : Fin n => ∃ j : Fin n, j.val=i.val+1 ∧ 1-x i ≠ 1-x j)).card = _
    simp only [ne_eq,sub_right_inj]
  change x ∈ univ.filter _ ↔ F x ∈ univ.filter (fun q : Word n=>jumps q≤k ∧ hammingDist q (F y)≤d)
  simp only [mem_filter,mem_univ,true_and,jp,ds]

theorem weight_flip {n : ℕ} (y : Word n) : ones y + ones (fun i=>1-y i) = n := by
  unfold ones
  rw [hammingDist_comm (fun _=>0) y,hammingDist_comm (fun _=>0) (fun i=>1-y i)]
  exact complement_dist y (fun _=>0)

/-- Reduction of the project inequality at variation two to the rooted central walk estimate. -/
theorem max_at_one_of_central {n d : ℕ} (hd : 2*d<n)
    (bound : ∀ y : Word n, 2*ones y ≤ n →
      (ones y ≤ d → n*(n-2*d-1) ≤ centralCount d y) ∧
      (d < ones y → n*(n-2*d)-2 ≤ centralCount d y)) (y : Word n) :
    volume n 2 d y ≤ volume n 2 d (fun _=>1) := by
  rw [volume_one hd]
  have small (x : Word n) (hx : 2*ones x≤n) : volume n 2 d x ≤ 1+n*d :=
    upper_of_central hd x hx (classification (by omega)) (bound x hx).1 (bound x hx).2
  by_cases hy : 2*ones y≤n
  · exact small y hy
  · rw [volume_flip y]
    have := weight_flip y
    exact small _ (by omega)

/-- A balanced center has two central constants, and all diagonal arcs are central. -/
theorem twice_volume_add_central {n h d : ℕ} (hn : n=2*h) (hd : d<h) (y : Word n)
    (hy : ones y=h) : 2*volume n 2 d y + centralCount d y = n*n := by
  have hs : 2*d<n := by omega
  have hw : 2*ones y≤n := by omega
  have mid : d < ones y ∧ ones y < n-d := by omega
  have hp := partition hs y
  rw [far_eq_close,if_pos mid] at hp
  have hv := volume_split y (d:=d) (classification (by omega))
  rw [constants_in_ball hs y hw,if_neg (by omega)] at hv
  change volume n 2 d y = 0+(closePairs d y).card at hv
  omega

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521

lemma centralPairs_eq {n d : ℕ} (y : Word n) :
    HammingIntervals.centralPairs d y = (centralCount d y : ℤ) := by
  unfold centralCount HammingIntervals.centralPairs
  rw [card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change (if d < hammingDist (arc (a,b)) y ∧ hammingDist (arc (a,b)) y+d<n then (1:ℤ) else 0) =
    (if d < hammingDist (arc (a,b)) y ∧ hammingDist (arc (a,b)) y<n-d then 1 else 0)
  split_ifs <;> omega

/-- The variation-two case of MO 491521, for every length and every radius below half length. -/
theorem variation_two {n d : ℕ} (hd : 2*d<n) (y : Word n) :
    volume n 2 d y ≤ volume n 2 d (fun _=>1) := by
  apply max_at_one_of_central hd _ y
  intro z hz
  have w : (ones z : ℤ) = HammingIntervals.weight z := HammingIntervals.zero_weight z
  have hdn : 2*d≤n := by omega
  have hds : 1≤n-2*d := by omega
  constructor
  · intro h
    have low := HammingIntervals.central_small hd z (by omega)
    rw [centralPairs_eq] at low
    zify [hdn,hds]
    exact low
  · intro h
    have high := HammingIntervals.central_large hd z (by omega) (by omega)
    rw [centralPairs_eq] at high
    by_cases hp : 2≤n*(n-2*d)
    · zify [hdn,hp]
      exact high
    · omega

end HammingCardinality

#print axioms HammingCardinality.variation_two
#print axioms HammingCardinality.volume_one

namespace HammingCardinality
open Finset OMA.S_mo_491521

theorem sparse_volume_central {n d : ℕ} (hd : 2*d<n) (y : Word n) (hy : ones y≤d) :
    2*volume n 2 d y + centralCount d y + n = 2+n*n := by
  have outside : ¬(d < ones y ∧ ones y < n-d) := by omega
  have p := partition hd y
  rw [far_eq_close,if_neg outside] at p
  have v := volume_split y (d:=d) (classification (by omega))
  rw [constants_in_ball hd y (by omega),if_pos hy] at v
  change volume n 2 d y = 1+(closePairs d y).card at v
  omega

theorem swap_dist_sum {n : ℕ} (a b : Fin n) (hab : a≠b) (y : Word n) :
    hammingDist (arc (a,b)) y + hammingDist (arc (b,a)) y=n := by
  change hammingDist (arc (a,b)) y + hammingDist (arc (a,b).swap) y=n
  rw [arc_swap (a,b) hab]
  exact complement_dist _ _

end HammingCardinality
