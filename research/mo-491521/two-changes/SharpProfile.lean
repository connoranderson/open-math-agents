import TwoChanges

namespace HammingCardinality
open Finset OMA.S_mo_491521
open HammingIntervals (walk)

def heightAt {n : ℕ} (hn : 0<n) (y : Word n) (a : Fin n) : ℤ := walk hn y a.val

def visitedHeights {n : ℕ} (H : Fin n → ℤ) : Finset ℤ := univ.image H

def visits {n : ℕ} (H : Fin n → ℤ) (u : ℤ) : ℕ :=
  (univ.filter (fun a : Fin n => H a=u)).card

lemma visits_total {n : ℕ} (H : Fin n → ℤ) : (∑ u ∈ visitedHeights H, visits H u)=n := by
  simpa [visits,visitedHeights] using (card_eq_sum_card_image H univ).symm

lemma visits_pos {n : ℕ} (H : Fin n → ℤ) {u : ℤ} (hu : u∈visitedHeights H) : 0<visits H u := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

lemma equal_pairs_count {n : ℕ} (H : Fin n → ℤ) :
    (univ.filter (fun p : Pair n => H p.1=H p.2)).card =
      ∑ u ∈ visitedHeights H, (visits H u)^2 := by
  let S := univ.filter (fun p : Pair n => H p.1=H p.2)
  let T (u : ℤ) := univ.filter (fun a : Fin n => H a=u)
  have into : (S : Set (Pair n)).MapsTo (fun p=>H p.1) (visitedHeights H) :=
    fun p _=>mem_image_of_mem _ (mem_univ p.1)
  change S.card = _
  rw [card_eq_sum_card_fiberwise into]
  apply sum_congr rfl
  intro u _
  have fiber : S.filter (fun p=>H p.1=u) = T u ×ˢ T u := by
    ext ⟨a,b⟩
    simp only [S,T,mem_filter,mem_univ,true_and,mem_product]
    exact ⟨fun ⟨ab,au⟩=>⟨au,ab.symm.trans au⟩, fun ⟨au,bu⟩=>⟨au.trans bu.symm,au⟩⟩
  rw [fiber,card_product,pow_two]
  rfl

lemma balanced_arc_distance {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (a b : Fin n) :
    (hammingDist (arc (a,b)) y : ℤ) = h + (heightAt hp y b - heightAt hp y a) := by
  have w : HammingIntervals.weight y = h := by
    rw [← HammingIntervals.zero_weight]
    exact_mod_cast hy
  change (hammingDist (HammingIntervals.orderedArc a b) y : ℤ) = _
  by_cases ab : a≤b
  · rw [HammingIntervals.orderedArc, if_pos ab,HammingIntervals.block_distance hp y ab,w]
    rfl
  · have ba := le_of_lt (lt_of_not_ge ab)
    have c := HammingIntervals.complementary_blocks b a y
    rw [HammingIntervals.block_distance hp y ba,w] at c
    rw [HammingIntervals.orderedArc,if_neg ab]
    unfold heightAt
    omega

theorem balanced_centralCount {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    centralCount (h-1) y = ∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u)^2 := by
  rw [←equal_pairs_count]
  unfold centralCount
  congr 1
  ext ⟨a,b⟩
  simp only [mem_filter,mem_univ,true_and]
  have := balanced_arc_distance hn hp y hy a b
  omega

private lemma square_choose (m : ℕ) : m^2 = m+2*m.choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith

lemma visits_squares {n : ℕ} (H : Fin n → ℤ) :
    (∑ u ∈ visitedHeights H, (visits H u)^2) = n + 2*∑ u ∈ visitedHeights H, (visits H u).choose 2 := by
  simp_rw [square_choose]
  rw [sum_add_distrib,←mul_sum,visits_total]

lemma remove_first_visit {n : ℕ} (H : Fin n→ℤ) :
    (∑ u ∈ visitedHeights H, (visits H u).choose 2) + (visitedHeights H).card =
     n + ∑ u ∈ visitedHeights H, (visits H u-1).choose 2 := by
  calc _ = (∑ u ∈ visitedHeights H, visits H u) +
          ∑ u ∈ visitedHeights H, (visits H u-1).choose 2 := by
         rw [card_eq_sum_ones,←sum_add_distrib,←sum_add_distrib]
         apply sum_congr rfl
         intro u hu
         have hp := visits_pos H hu
         generalize visits H u = m at *
         cases m with
         | zero => omega
         | succ m => simp [Nat.choose_succ_succ,add_comm,add_left_comm,add_assoc]
       _ = _ := by rw [visits_total]

theorem balanced_deficit_pairs {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    1+(n:ℤ)*(h-1)-(volume n 2 (h-1) y : ℤ) =
      1-(h:ℤ)+(∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u).choose 2 : ℕ) := by
  have count := twice_volume_add_central hn (show h-1<h by omega) y hy
  rw [balanced_centralCount hn hp y hy,visits_squares] at count
  zify at count hn
  push_cast
  nlinarith [congrArg (fun t : ℤ=>t*(n:ℤ)) hn]

theorem balanced_deficit_profile {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    1+(n:ℤ)*(h-1)-(volume n 2 (h-1) y : ℤ) =
      1+(h:ℤ)-(visitedHeights (heightAt hp y)).card+
       (∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u-1).choose 2 : ℕ) := by
  rw [balanced_deficit_pairs hn hp y hy]
  have t := remove_first_visit (heightAt hp y)
  omega

theorem balanced_deficit_span {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (R : ℤ) (range_card : ((visitedHeights (heightAt hp y)).card : ℤ)=R+1) :
    1+(n:ℤ)*(h-1)-(volume n 2 (h-1) y : ℤ) =
       (h:ℤ)-R+(∑ u ∈ visitedHeights (heightAt hp y), (visits (heightAt hp y) u-1).choose 2 : ℕ) := by
  rw [balanced_deficit_profile hn hp y hy,range_card]
  ring

end HammingCardinality

/-! Equality at the balanced middle radius in Hailin Wang’s two-change Hamming-ball problem.
The reduction proposed by @Rainbows4Blood (Left to Solve PR 159606) states the sharp maximum.
This module characterizes all balanced words attaining that maximum. -/


namespace HammingIntervals
open Finset

def walkLevels (W : ℕ → ℤ) (n : ℕ) : Finset ℤ := (range n).image W

theorem walkLevels_nonempty (W : ℕ → ℤ) {n : ℕ} (hn : 0<n) :
    (walkLevels W n).Nonempty := ⟨W 0,mem_image.mpr ⟨0,mem_range.mpr hn,rfl⟩⟩

def walkLow (W : ℕ → ℤ) {n : ℕ} (hn : 0<n) : ℤ :=
  (walkLevels W n).min' (walkLevels_nonempty W hn)

def walkHigh (W : ℕ → ℤ) {n : ℕ} (hn : 0<n) : ℤ :=
  (walkLevels W n).max' (walkLevels_nonempty W hn)

theorem walk_level_between {W : ℕ → ℤ} {n : ℕ} (hn : 0<n) {x : ℤ}
    (hx : x∈walkLevels W n) : walkLow W hn ≤ x ∧ x ≤ walkHigh W hn :=
  ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩

private theorem level_representative {W : ℕ → ℤ} {n : ℕ} {x : ℤ}
    (hx : x∈walkLevels W n) : ∃ j<n, W j=x := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ⟨j,mem_range.mp hj,rfl⟩

private theorem unit_between {W : ℕ → ℤ}
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1) (i l : ℕ) :
    W (i+l) - W i ≤ l ∧ W i-W (i+l) ≤ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have step := steps (i+l)
    rw [Nat.add_succ,Nat.succ_eq_add_one (i+l)]
    push_cast
    omega

private theorem unit_intermediate {W : ℕ → ℤ}
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (i l : ℕ) {x : ℤ} (lo : W i≤x) (hi : x≤W (i+l)) :
    ∃ j≤l, W (i+j)=x := by
  induction l with
  | zero => exact ⟨0,le_rfl,by simpa using le_antisymm lo (by simpa using hi)⟩
  | succ l ih =>
    by_cases mid : x≤W (i+l)
    · obtain ⟨j,hj,hx⟩ := ih mid
      exact ⟨j,by omega,hx⟩
    · have step := steps (i+l)
      rw [Nat.add_succ,Nat.succ_eq_add_one (i+l)] at hi
      exact ⟨l+1,le_rfl,by rw [Nat.add_succ,Nat.succ_eq_add_one (i+l)]; omega⟩

private theorem rotated_end {W : ℕ → ℤ} {n i j : ℕ}
    (period : ∀ k, W (k+n)=W k) (hi : i<n) (hj : j<n) :
    ∃ l<n, W (i+l)=W j := by
  by_cases p : i≤j
  · exact ⟨j-i,by omega,by rw [show i+(j-i)=j by omega]⟩
  · exact ⟨j+n-i,by omega,by rw [show i+(j+n-i)=j+n by omega,period]⟩

theorem walkLevels_eq_Icc {W : ℕ → ℤ} {n : ℕ} (hn : 0<n)
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (period : ∀ k, W (k+n)=W k) :
    walkLevels W n = Icc (walkLow W hn) (walkHigh W hn) := by
  ext x
  rw [mem_Icc]
  constructor
  · exact walk_level_between hn
  · rintro ⟨lo,hi⟩
    obtain ⟨i,il,ival⟩ := level_representative ((walkLevels W n).min'_mem (walkLevels_nonempty W hn))
    obtain ⟨j,jl,jval⟩ := level_representative ((walkLevels W n).max'_mem (walkLevels_nonempty W hn))
    change W i=walkLow W hn at ival
    change W j=walkHigh W hn at jval
    obtain ⟨l,hl,endV⟩ := rotated_end period il jl
    obtain ⟨q,hq,qVal⟩ := unit_intermediate steps i l (x:=x) (by omega) (by omega)
    by_cases small : i+q<n
    · exact mem_image.mpr ⟨i+q,mem_range.mpr small,qVal⟩
    · have lift := period (i+q-n)
      rw [show i+q-n+n=i+q by omega] at lift
      exact mem_image.mpr ⟨i+q-n,mem_range.mpr (by omega),by omega⟩

/-- The cyclic interval of ascending steps, followed by its equal-length descending interval. -/
def oneMountain (W : ℕ → ℤ) (h : ℕ) : Prop :=
  ∃ i<2*h, (∀ j<h, W (i+j+1)=W (i+j)+1) ∧
    ∀ j<h, W (i+h+j)=W (i+h+j+1)+1

private theorem straight_up {W : ℕ → ℤ}
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1) (i l : ℕ)
    (equal : W (i+l)=W i+l) :
    ∀ j<l, W (i+j+1)=W (i+j)+1 := by
  intro j hj
  have before := unit_between steps i j
  have after := unit_between steps (i+j+1) (l-(j+1))
  rw [show i+j+1+(l-(j+1))=i+l by omega] at after
  have lengths : (↑(l-(j+1)):ℤ) = l-j-1 := by omega
  have step := steps (i+j)
  omega

private theorem straight_down {W : ℕ → ℤ}
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1) (i l : ℕ)
    (equal : W i=W (i+l)+l) :
    ∀ j<l, W (i+j)=W (i+j+1)+1 := by
  intro j hj
  have before := unit_between steps i j
  have after := unit_between steps (i+j+1) (l-(j+1))
  rw [show i+j+1+(l-(j+1))=i+l by omega] at after
  have lengths : (↑(l-(j+1)):ℤ) = l-j-1 := by omega
  have step := steps (i+j)
  omega

theorem balanced_walk_range {W : ℕ → ℤ} {h : ℕ} (hh : 0<h)
    (steps : ∀ k, W (k+1)=W k+1 ∨ W k=W (k+1)+1)
    (period : ∀ k, W (k+2*h)=W k) :
    let hn : 0<2*h := by omega
    walkHigh W hn-walkLow W hn ≤ h ∧
    (walkHigh W hn-walkLow W hn=h ↔ oneMountain W h) := by
  intro hn
  obtain ⟨i,il,ival⟩ := level_representative ((walkLevels W (2*h)).min'_mem (walkLevels_nonempty W hn))
  obtain ⟨j,jl,jval⟩ := level_representative ((walkLevels W (2*h)).max'_mem (walkLevels_nonempty W hn))
  change W i=walkLow W hn at ival
  change W j=walkHigh W hn at jval
  obtain ⟨l,hl,endV⟩ := rotated_end period il jl
  have A := unit_between steps i l
  have B := unit_between steps (i+l) (2*h-l)
  rw [show i+l+(2*h-l)=i+2*h by omega,period] at B
  have lengths : (↑(2*h-l):ℤ)=2*(h:ℤ)-l := by omega
  have bound : walkHigh W hn-walkLow W hn ≤ h := by omega
  refine ⟨bound,?_,?_⟩
  · intro equal
    have L : l=h := by omega
    subst l
    refine ⟨i,il,straight_up steps i h (by omega),straight_down steps (i+h) h ?_⟩
    rw [show i+h+h=i+2*h by omega,period]
    omega
  · rintro ⟨s,hs,up,_down⟩
    have acc (l : ℕ) (hl : l≤h) : W (s+l)=W s+l := by
      induction l with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ,up j (by omega),ih (by omega)]
        push_cast
        ring
    have e := acc h le_rfl
    have base := walk_level_between (W:=W) hn
      (mem_image.mpr ⟨s,mem_range.mpr hs,rfl⟩ : W s ∈ walkLevels W (2*h))
    have middle : W (s+h)∈walkLevels W (2*h) := by
      by_cases a : s+h<2*h
      · exact mem_image.mpr ⟨s+h,mem_range.mpr a,rfl⟩
      · have q := period (s+h-2*h)
        rw [show s+h-2*h+2*h=s+h by omega] at q
        exact mem_image.mpr ⟨s+h-2*h,mem_range.mpr (by omega),q.symm⟩
    have mid := walk_level_between hn middle
    omega

end HammingIntervals
namespace HammingIntervals
open Finset

def walkLocalTime (W : ℕ → ℤ) (n : ℕ) (c : ℤ) : ℕ :=
  ((range n).filter (fun i=>W i=c)).card

private theorem rotated_time {W : ℕ → ℤ} {n s : ℕ} (hs : s<n)
    (period : ∀ k, W (k+n)=W k) (c : ℤ) :
    walkLocalTime W n c = ∑ j ∈ range n, if W (s+j)=c then 1 else 0 := by
  have hn : 0<n := by omega
  let : NeZero n := ⟨by omega⟩
  let base : Fin n := ⟨s,hs⟩
  let F (k : Fin n) : ℕ := if W k.val=c then 1 else 0
  have factor (k : Fin n) : (if W (s+k.val)=c then 1 else 0)=F (base+k) := by
    have e : (base+k).val=(s+k.val)%n := rfl
    have ee : W (s+k.val)=W (base+k).val := by
      by_cases low : s+k.val<n
      · rw [e,Nat.mod_eq_of_lt low]
      · have m : (s+k.val)%n = s+k.val-n := by
          rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        have p := period (s+k.val-n)
        rw [show s+k.val-n+n=s+k.val by omega] at p
        simpa [e,m] using p
    simp only [F,ee]
  unfold walkLocalTime
  rw [card_filter,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin n, F j) = _
  simp_rw [factor]
  exact (Equiv.sum_comp (Equiv.addLeft base) F).symm

/-- Each height occurs at most twice per period in the equality case for the range. -/
theorem mountain_localTime_le_two {W : ℕ → ℤ} {h : ℕ}
    (period : ∀ k, W (k+2*h)=W k) (mountain : oneMountain W h) (c : ℤ) :
    walkLocalTime W (2*h) c ≤ 2 := by
  obtain ⟨s,hs,up,down⟩ := mountain
  have U (j : ℕ) (hj : j≤h) : W (s+j)=W s+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ,up j (by omega),ih (by omega)]
      push_cast
      ring
  have D (j : ℕ) (hj : j≤h) : W (s+h+j)=W (s+h)-j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := down j (by omega)
      have b := ih (by omega)
      rw [Nat.add_succ,Nat.succ_eq_add_one (s+h+j)]
      push_cast
      omega
  have one (f : ℕ → ℤ) (F : ∀ i<h, ∀ j<h, f i=f j → i=j) :
      (∑ i ∈ range h, if f i=c then 1 else 0) ≤ 1 := by
    rw [← card_filter]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ii,ic⟩ := mem_filter.mp hi
    obtain ⟨jj,jc⟩ := mem_filter.mp hj
    exact F i (mem_range.mp ii) j (mem_range.mp jj) (ic.trans jc.symm)
  have a := one (fun j=>W (s+j)) (fun i hi j hj e=>by
    have l := U i (le_of_lt hi)
    have r := U j (le_of_lt hj)
    omega)
  have b := one (fun j=>W (s+h+j)) (fun i hi j hj e=>by
    have l := D i (le_of_lt hi)
    have r := D j (le_of_lt hj)
    omega)
  rw [rotated_time hs period,show 2*h=h+h by omega,sum_range_add]
  simp only [←Nat.add_assoc]
  omega

end HammingIntervals

namespace HammingCardinality
open Finset OMA.S_mo_491521
open HammingIntervals (walk walkLevels walkLow walkHigh walkLocalTime oneMountain)

private theorem levels_eq {n : ℕ} (W : ℕ → ℤ) :
    visitedHeights (fun i : Fin n=>W i.val)=walkLevels W n := by
  ext c
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩

private theorem time_eq {n : ℕ} (W : ℕ → ℤ) (c : ℤ) :
    visits (fun i : Fin n=>W i.val) c = walkLocalTime W n c := by
  unfold visits walkLocalTime
  rw [card_filter,card_filter,←Fin.sum_univ_eq_sum_range]

lemma balanced_extent {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    ((visitedHeights (heightAt hp y)).card : ℤ) =
      walkHigh (walk hp y) hp - walkLow (walk hp y) hp + 1 := by
  have weight : HammingIntervals.weight y=h := by
    rw [←HammingIntervals.zero_weight]
    exact_mod_cast hy
  have period (k : ℕ) : walk hp y (k+n)=walk hp y k := by
    rw [HammingIntervals.walk_period,weight]; omega
  change ((visitedHeights (fun i : Fin n=>walk hp y i.val)).card : ℤ) = _
  rw [levels_eq, HammingIntervals.walkLevels_eq_Icc hp (HammingIntervals.walk_step hp y) period, Int.card_Icc]
  have h := HammingIntervals.walk_level_between hp ((walkLevels (walk hp y) n).min'_mem
    (HammingIntervals.walkLevels_nonempty _ hp))
  change _ ∧ walkLow (walk hp y) hp≤walkHigh (walk hp y) hp at h
  omega

/-- Among balanced centers of even length, the sharp two-change bound at radius h−1 is
attained exactly when the lifted walk consists of one rising and one falling half-period. -/
theorem balanced_equality_mountain {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    volume n 2 (h-1) y = 1+n*(h-1) ↔ oneMountain (walk hp y) h := by
  subst n
  let W := walk hp y
  let R := walkHigh W hp-walkLow W hp
  have weight : HammingIntervals.weight y=h := by
    rw [←HammingIntervals.zero_weight]
    exact_mod_cast hy
  have period (k : ℕ) : W (k+2*h)=W k := by
    unfold W
    rw [HammingIntervals.walk_period,weight]
    omega
  have span := balanced_deficit_span (n:=2*h) (h:=h) rfl hp y hy R (balanced_extent rfl hp y hy)
  obtain ⟨bound,equal⟩ := HammingIntervals.balanced_walk_range (W:=W)
    (by omega : 0<h) (HammingIntervals.walk_step hp y) period
  change R≤h at bound
  change R=h ↔ oneMountain W h at equal
  have castD : ((h-1:ℕ):ℤ)=(h:ℤ)-1 := by omega
  constructor
  · intro vol
    apply equal.mp
    have v : (volume (2*h) 2 (h-1) y : ℤ) = 1+(2*(h:ℤ))*((h:ℤ)-1) := by
      rw [vol]
      push_cast [castD]
      ring
    push_cast at span
    have nonnegative : 0 ≤ ∑ x ∈ visitedHeights (heightAt hp y), ((visits (heightAt hp y) x-1).choose 2 : ℤ) := by positivity
    omega
  · intro mountain
    have zero : ∀ u:ℤ, (visits (heightAt hp y) u-1).choose 2=0 := by
      intro u
      apply Nat.choose_eq_zero_of_lt
      have atMost := HammingIntervals.mountain_localTime_le_two period mountain u
      change visits (fun i : Fin (2*h)=>W i.val) u-1 < 2
      rw [time_eq]; omega
    simp only [zero,sum_const_zero,Nat.cast_zero,add_zero] at span
    have r := equal.mpr mountain
    have v : (volume (2*h) 2 (h-1) y : ℤ) = (1+((2*h):ℕ)*(h-1):ℕ) := by
      push_cast [castD] at span ⊢
      omega
    exact_mod_cast v

/-- A balanced word with a single cyclic block of zeros followed by a single cyclic block
of ones. Either block may wrap past index zero. -/
def cyclicHalfBlocks {n : ℕ} (hp : 0<n) (h : ℕ) (y : Word n) : Prop :=
  ∃ s<n, (∀ j<h, y ⟨(s+j)%n,Nat.mod_lt _ hp⟩=0) ∧
    ∀ j<h, y ⟨(s+h+j)%n,Nat.mod_lt _ hp⟩=1

private theorem walk_up_iff {n : ℕ} (hp : 0<n) (y : Word n) (k : ℕ) :
    walk hp y (k+1) = walk hp y k+1 ↔ y ⟨k%n,Nat.mod_lt _ hp⟩=0 := by
  simp only [walk,sum_range_succ,HammingIntervals.increment]
  split_ifs <;> omega

private theorem walk_down_iff {n : ℕ} (hp : 0<n) (y : Word n) (k : ℕ) :
    walk hp y k = walk hp y (k+1)+1 ↔ y ⟨k%n,Nat.mod_lt _ hp⟩=1 := by
  simp only [walk,sum_range_succ]
  change walk hp y k = (walk hp y k + HammingIntervals.increment _) + 1 ↔ _
  generalize y ⟨k%n,Nat.mod_lt _ hp⟩ = v
  fin_cases v <;> simp [HammingIntervals.increment]
  omega

/-- Exact equality criterion for the original Hamming-ball cardinality. -/
theorem balanced_two_change_extremizers {n h : ℕ} (hn : n=2*h) (hp : 0<n)
    (y : Word n) (hy : ones y=h) :
    volume n 2 (h-1) y = 1+n*(h-1) ↔ cyclicHalfBlocks hp h y := by
  rw [balanced_equality_mountain hn hp y hy]
  unfold oneMountain cyclicHalfBlocks
  subst n
  simp_rw [walk_up_iff,walk_down_iff]

end HammingCardinality

#print axioms HammingCardinality.balanced_deficit_profile
#print axioms HammingCardinality.balanced_two_change_extremizers
