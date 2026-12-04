import SharpProfile
import Geometry

/-! A balanced word admits a one- or two-edge improving exchange at cutoff two and radius one below half length. -/

namespace HammingFold
open Finset

private lemma twice_choose (m : ℕ) : m^2=m+2*m.choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

private lemma twice_product (a b : ℕ) : 2*(a*b)≤a^2+b^2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ)-b)]

private lemma level_budget (a b : ℕ) (a0 : 0<a) (b0 : 0<b) :
    a^2+b^2+(a+b-2) ≤ 2*(a+b).choose 2 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have h := twice_choose (a+1+(b+1))
      have e : a+1+(b+1)-2=a+b := by omega
      rw [e]
      nlinarith [Nat.zero_le (a*b)]

private lemma reflected_sum (R : ℕ) (f : ℕ→ℕ) :
    (∑ u ∈ Ioo 0 R, f (R-u)) = ∑ u ∈ Ioo 0 R, f u := by
  have self (u : ℕ) (hu : u ∈ Ioo 0 R) : R-u∈Ioo 0 R := by
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hu
    exact mem_Ioo.mpr ⟨by omega,by omega⟩
  have inv (u : ℕ) (hu : u ∈ Ioo 0 R) : R-(R-u)=u := by
    have := (mem_Ioo.mp hu).2
    omega
  exact sum_nbij' (fun u=>R-u) (fun u=>R-u) self self inv inv (fun _ _=>rfl)

/-- Folding one crossing path cannot increase the central pair count. -/
theorem folded_count_le (R : ℕ) (A B c : ℕ → ℕ) (hR : 2≤R)
    (pos : ∀ u ∈ Ioo 0 R, 0<A u ∧ 0<B u)
    (splitCount : ∀ u ∈ Ioo 0 R, c u=A u+B u)
    (endpoint2 : R=2 → c 1=c 0+c R)
    (endpoints : 3≤R → c 0+1≤c 1 ∧ c R+1≤c (R-1)) :
    c 0*c R + (∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      1+(c 0).choose 2+(c R).choose 2+∑ u ∈ Ioo 0 R, (c u).choose 2 := by
  have reflect : 2*(∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      (∑ u ∈ Ioo 0 R, (A u)^2) + (∑ u ∈ Ioo 0 R, (B u)^2) := by
    rw [←reflected_sum R (fun u=>(B u)^2),mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun u _=>twice_product (A u) (B (R-u)))
  have budget : (∑ u ∈ Ioo 0 R, (A u)^2)+(∑ u ∈ Ioo 0 R, (B u)^2)+
      (∑ u ∈ Ioo 0 R, (c u-2)) ≤ 2*(∑ u ∈ Ioo 0 R, (c u).choose 2) := by
    calc _ = ∑ u ∈ Ioo 0 R, ((A u)^2+(B u)^2+(c u-2)) := by simp only [sum_add_distrib]
         _ ≤ _ := by
           rw [mul_sum]
           apply sum_le_sum
           intro u hu
           rw [splitCount u hu]
           exact level_budget (A u) (B u) (pos u hu).1 (pos u hu).2
  have reserve : c 0+c R ≤ 2 + ∑ u ∈ Ioo 0 R, (c u-2) := by
    by_cases e : R=2
    · subst R
      rw [show Ioo 0 2 = ({1}:Finset ℕ) by decide,sum_singleton]
      have := endpoint2 rfl
      omega
    · have h3 : 3≤R := by omega
      obtain ⟨lo,hi⟩ := endpoints h3
      have subset : ({1,R-1} : Finset ℕ) ⊆ Ioo 0 R := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact mem_Ioo.mpr ⟨by omega,by omega⟩
        · rw [mem_singleton.mp hu]
          exact mem_Ioo.mpr ⟨by omega,by omega⟩
      have portion := sum_le_sum_of_subset_of_nonneg (f:=fun u=>c u-2) subset (by intros; omega)
      simp [show (1:ℕ)≠R-1 by omega] at portion
      omega
  have endSq := twice_product (c 0) (c R)
  have l := twice_choose (c 0)
  have r := twice_choose (c R)
  omega

end HammingFold

namespace HammingFold
open Finset Fin.NatCast

/-- Number of cyclic sample times at an integral height. -/
def samples {n : ℕ} (H : Fin n→ℕ) (u : ℕ) : ℕ := (univ.filter (fun i=>H i=u)).card

/-- A nonnegative closed nearest-neighbor walk reaching levels 0 and 2 has a 2-to-1 edge. -/
private lemma down_to_one {n : ℕ} [NeZero n] (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bottom : ∃ i, H i=0) (high : ∃ i, 2 ≤ H i) :
    ∃ i, H i=2 ∧ H (i+1)=1 := by
  obtain ⟨a,ha⟩ := high
  obtain ⟨b,hb⟩ := bottom
  let q (k : ℕ) := a + (k : Fin n)
  have attain : ∃ k, H (q k) ≤ 1 := by
    refine ⟨(b-a).val,?_⟩
    simp [q,hb]
  let m := Nat.find attain
  have low : H (q m) ≤ 1 := Nat.find_spec attain
  have pos : 0 < m := by
    by_contra! he
    have eq : m=0 := by omega
    simp [eq,q] at low
    omega
  have prev : ¬ H (q (m-1)) ≤ 1 := Nat.find_min attain (show m-1 < m by omega)
  have shift : q (m-1)+1=q m := by
    change (a+((m-1:ℕ):Fin n))+1 = a+(m:Fin n)
    rw [add_assoc,←Nat.cast_one (R:=Fin n),←Nat.cast_add,show m-1+1=m by omega]
  have e := step (q (m-1))
  rw [shift] at e
  exact ⟨q (m-1),by omega,by rw [shift]; omega⟩

private lemma shift_sum {n : ℕ} [NeZero n] (f : Fin n→ℕ) :
    ∑ i : Fin n, f (i+1) = ∑ i : Fin n, f i :=
  Equiv.sum_comp (Equiv.addRight (1:Fin n)) f

private lemma more_at_one {n : ℕ} [NeZero n] (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bottom : ∃ i, H i=0) (high : ∃ i, 2 ≤ H i) :
    samples H 0+1 ≤ samples H 1 := by
  obtain ⟨q,hq,hs⟩ := down_to_one H step bottom high
  unfold samples
  rw [card_filter,card_filter,←shift_sum (fun i=>if H i=1 then 1 else 0)]
  have bump : (∑ i : Fin n, if i=q then 1 else 0)=1 := by simp
  conv_lhs => rhs; rw [←bump]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases same : i=q
  · subst i; simp [hq,hs]
  · have s := step i
    split_ifs <;> omega

/-- Endpoint incidence constraints for every cyclic nearest-neighbor walk spanning [0,R]. -/
theorem endpoint_incidence {n : ℕ} [NeZero n] (R : ℕ) (hR : 2 ≤ R) (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bound : ∀ i, H i ≤ R) (bottom : ∃ i, H i=0) (top : ∃ i, H i=R) :
    (R=2 → samples H 1=samples H 0+samples H R) ∧
      (3 ≤ R → samples H 0+1 ≤ samples H 1 ∧ samples H R+1 ≤ samples H (R-1)) := by
  constructor
  · rintro rfl
    unfold samples
    rw [card_filter,card_filter,card_filter,←shift_sum (fun i=>if H i=1 then 1 else 0),←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have s := step i
    have a := bound i
    have b := bound (i+1)
    split_ifs <;> omega
  · intro _
    have high : ∃ i, 2 ≤ H i := by obtain ⟨i,hi⟩ := top; exact ⟨i,by omega⟩
    refine ⟨more_at_one H step bottom high,?_⟩
    let G (i : Fin n) := R-H i
    have rev (i : Fin n) : G (i+1)=G i+1 ∨ G i=G (i+1)+1 := by
      have s := step i
      have a := bound i
      have b := bound (i+1)
      unfold G; omega
    have g0 : ∃ i, G i=0 := by
      obtain ⟨i,hi⟩ := top; exact ⟨i,by simp [G,hi]⟩
    have g2 : ∃ i, 2 ≤ G i := by
      obtain ⟨i,hi⟩ := bottom; exact ⟨i,by simpa [G,hi] using hR⟩
    have gr := more_at_one G rev g0 g2
    have reflect (u : ℕ) (hu : u ≤ R) : samples G u=samples H (R-u) := by
      unfold samples
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and,G]
      have := bound i
      omega
    simpa only [reflect 0 (by omega),reflect 1 (by omega),Nat.sub_zero] using gr

theorem folded_walk_count_le {n : ℕ} [NeZero n] (R : ℕ) (hR : 2 ≤ R) (H : Fin n→ℕ)
    (step : ∀ i, H (i+1)=H i+1 ∨ H i=H (i+1)+1)
    (bound : ∀ i, H i ≤ R) (bottom : ∃ i, H i=0) (top : ∃ i, H i=R)
    (A B : ℕ→ℕ) (pos : ∀ u ∈ Ioo 0 R, 0 < A u ∧ 0 < B u)
    (splitCount : ∀ u ∈ Ioo 0 R, samples H u=A u+B u) :
    samples H 0*samples H R + (∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      1+(samples H 0).choose 2+(samples H R).choose 2+
      ∑ u ∈ Ioo 0 R, (samples H u).choose 2 := by
  obtain ⟨e2,e3⟩ := endpoint_incidence R hR H step bound bottom top
  exact folded_count_le R A B (samples H) hR pos splitCount e2 e3

end HammingFold

namespace HammingCardinality
open Finset HammingIntervals

lemma balanced_height_step {n h : ℕ} [NeZero n] (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (i : Fin n) :
    heightAt hp y (i+1)=heightAt hp y i+1 ∨ heightAt hp y i=heightAt hp y (i+1)+1 := by
  have w : weight y=h := by rw [←zero_weight]; exact_mod_cast hy
  have period := walk_period hp y 0
  simp only [zero_add] at period
  have closed : walk hp y n=walk hp y 0 := by omega
  have one : (1:Fin n).val=1 := by
    change 1 % n=1
    exact Nat.mod_eq_of_lt (by omega)
  have idx : (i+1).val=(i.val+1)%n := by rw [Fin.val_add,one]
  have eq : walk hp y (i+1).val=walk hp y (i.val+1) := by
    rw [idx]
    by_cases short : i.val+1 < n
    · rw [Nat.mod_eq_of_lt short]
    · rw [show i.val+1=n by omega,Nat.mod_self]
      exact closed.symm
  simpa only [heightAt,eq] using walk_step hp y i.val

/-- Endpoint incidence holds for the actual centered prefix heights of each balanced binary word. -/
theorem balanced_height_incidence {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (hR : 2 ≤ R) (L : ℤ)
    (bounds : ∀ i, L ≤ heightAt hp y i ∧ heightAt hp y i ≤ L+R)
    (lo : ∃ i, heightAt hp y i=L) (hi : ∃ i, heightAt hp y i=L+R) :
    let c := fun u : ℕ => visits (heightAt hp y) (L+u)
    (R=2 → c 1=c 0+c R) ∧ (3 ≤ R → c 0+1 ≤ c 1 ∧ c R+1 ≤ c (R-1)) := by
  let : NeZero n := ⟨by omega⟩
  let H (i : Fin n) := (heightAt hp y i-L).toNat
  have val (i : Fin n) : (H i : ℤ)=heightAt hp y i-L := by
    exact Int.toNat_of_nonneg (by have := (bounds i).1; omega)
  have s (i : Fin n) : H (i+1)=H i+1 ∨ H i=H (i+1)+1 := by
    have st := balanced_height_step hn hp y hy i
    have v1 := val i
    have v2 := val (i+1)
    omega
  have cap (i : Fin n) : H i ≤ R := by have := val i; have := (bounds i).2; omega
  have bot : ∃ i, H i=0 := by obtain ⟨i,q⟩ := lo; exact ⟨i,by have := val i; omega⟩
  have top : ∃ i, H i=R := by obtain ⟨i,q⟩ := hi; exact ⟨i,by have := val i; omega⟩
  have counted (u : ℕ) : HammingFold.samples H u=visits (heightAt hp y) (L+u) := by
    unfold HammingFold.samples visits
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    have := val i
    omega
  simpa only [counted] using HammingFold.endpoint_incidence R hR H s cap bot top

theorem balanced_folded_count {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) (hR : 2 ≤ R) (L : ℤ)
    (bounds : ∀ i, L ≤ heightAt hp y i ∧ heightAt hp y i ≤ L+R)
    (lo : ∃ i, heightAt hp y i=L) (hi : ∃ i, heightAt hp y i=L+R)
    (A B : ℕ→ℕ) (pos : ∀ u ∈ Ioo 0 R, 0 < A u ∧ 0 < B u)
    (splitCount : ∀ u ∈ Ioo 0 R, visits (heightAt hp y) (L+u)=A u+B u) :
    let c := fun u : ℕ => visits (heightAt hp y) (L+u)
    c 0*c R + (∑ u ∈ Ioo 0 R, A u*B (R-u)) ≤
      1+(c 0).choose 2+(c R).choose 2+∑ u ∈ Ioo 0 R, (c u).choose 2 := by
  obtain ⟨e2,e3⟩ := balanced_height_incidence hn hp y hy hR L bounds lo hi
  exact HammingFold.folded_count_le R A B _ hR pos splitCount e2 e3

end HammingCardinality

namespace HammingFold
open Finset

def partAt {n : ℕ} (H : Fin n → ℕ) (C : Finset (Fin n)) (u : ℕ) :=
  C.filter (fun i => H i=u)

def allAt {n : ℕ} (H : Fin n → ℕ) (u : ℕ) :=
  univ.filter (fun i => H i=u)

/-- Cut the word at its minimum and maximum and reverse the signs on the returning segment. -/
def foldedHeight {n : ℕ} (H : Fin n → ℕ) (C : Finset (Fin n)) (R : ℕ) (i : Fin n) : ℕ :=
  if i∈C then H i else 2*R-H i

def middleIncreasing {n : ℕ} (W : Fin n → ℕ) (R : ℕ) :=
  (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ W p.1+R=W p.2)

lemma middle_interior_filter {n R : ℕ} (H : Fin n → ℕ) (C : Finset (Fin n)) (u : ℕ)
    (hu : u ∈ Ioo 0 R) (bound : ∀ i, H i ≤ R) :
    (middleIncreasing (foldedHeight H C R) R).filter (fun p => H p.1=u) ⊆
      partAt H C u ×ˢ partAt H (univ\C) (R-u) := by
  intro p hp
  obtain ⟨hm,hpU⟩ := mem_filter.mp hp
  have diff := (mem_filter.mp hm).2.2
  have p1 := bound p.1
  have p2 := bound p.2
  obtain ⟨lo,hi⟩ := mem_Ioo.mp hu
  unfold foldedHeight at diff
  unfold partAt
  simp only [mem_product,mem_filter,mem_sdiff,mem_univ,true_and]
  by_cases a : p.1∈C <;> by_cases b : p.2∈C <;> simp [a,b] at diff ⊢ <;> omega

lemma endpoint_pair {n R : ℕ} (hr : 0<R) (H : Fin n → ℕ) (C : Finset (Fin n))
    (bounded : ∀ i, H i ≤ R) {p : Fin n × Fin n}
    (hm : p∈middleIncreasing (foldedHeight H C R) R)
    (endpt : H p.1=0 ∨ H p.1=R) :
    (H p.1=0 ∧ H p.2=R) ∨ (H p.1=R ∧ H p.2=0) := by
  have b := bounded p.2
  have diff := (mem_filter.mp hm).2.2
  unfold foldedHeight at diff
  split_ifs at diff <;> omega

lemma folded_pair_upper {n R : ℕ} (hr : 0<R) (H : Fin n → ℕ) (C : Finset (Fin n))
    (bounded : ∀ i, H i ≤ R) :
    (middleIncreasing (foldedHeight H C R) R).card ≤
      (allAt H 0).card*(allAt H R).card+
        ∑ u ∈ Ioo 0 R, (partAt H C u).card*(partAt H (univ\C) (R-u)).card := by
  classical
  let M := middleIncreasing (foldedHeight H C R) R
  let E := M.filter (fun p => H p.1=0 ∨ H p.1=R)
  let I := M.filter (fun p => ¬ (H p.1=0 ∨ H p.1=R))
  have halves : E.card+I.card=M.card :=
    card_filter_add_card_filter_not (s:=M) (fun p => H p.1=0 ∨ H p.1=R)
  let orient (p : Fin n × Fin n) := if H p.1=0 then p else p.swap
  have ebd : E.card ≤ (allAt H 0 ×ˢ allAt H R).card := by
    apply card_le_card_of_injOn orient
    · intro p hp
      obtain ⟨hm,alt⟩ := mem_filter.mp hp
      have ends := endpoint_pair hr H C bounded hm alt
      change orient p ∈ allAt H 0 ×ˢ allAt H R
      simp only [orient,allAt,mem_product,mem_filter,mem_univ,true_and]
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · simp [a,b]
      · simp [a,hr.ne',b]
    · intro p hp q hq eq
      have pl := (mem_filter.mp (mem_filter.mp hp).1).2.1
      have ql := (mem_filter.mp (mem_filter.mp hq).1).2.1
      change p.1 < p.2 at pl
      change q.1 < q.2 at ql
      dsimp only [orient] at eq
      split_ifs at eq with a b b
      · exact eq
      · have e1 := congrArg Prod.fst eq
        have e2 := congrArg Prod.snd eq
        change p.1=q.2 at e1; change p.2=q.1 at e2; omega
      · have e1 := congrArg Prod.fst eq
        have e2 := congrArg Prod.snd eq
        change p.2=q.1 at e1; change p.1=q.2 at e2; omega
      · exact congrArg Prod.swap eq
  rw [card_product] at ebd
  have rangeH (p : Fin n × Fin n) (hp : p∈I) : H p.1∈Ioo 0 R := by
    have h := (mem_filter.mp hp).2
    change ¬(H p.1=0 ∨ H p.1=R) at h
    have := bounded p.1
    exact mem_Ioo.mpr (by omega)
  have ibd : I.card ≤ ∑ u ∈ Ioo 0 R, (partAt H C u).card*(partAt H (univ\C) (R-u)).card := by
    rw [card_eq_sum_card_fiberwise (f:=fun p : Fin n × Fin n => H p.1) rangeH]
    apply sum_le_sum; intro u hu
    rw [←card_product]
    apply card_le_card
    intro p hp
    obtain ⟨hI,hU⟩ := mem_filter.mp hp
    exact middle_interior_filter H C u hu bounded (mem_filter.mpr ⟨(mem_filter.mp hI).1,hU⟩)
  change M.card ≤ _
  omega
end HammingFold

namespace HammingCardinality
open Finset OMA.S_mo_491521 HammingFold

theorem sparse_central_count {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hr : 0<R)
    (z : Word n) (hz : ones z+R=h) (W : Fin n→ℕ) (K : ℤ)
    (translate : ∀ i, heightAt hp z i=K+W i) :
    centralCount (h-1) z=2*(middleIncreasing W R).card := by
  let S := univ.filter (fun p : Pair n =>
    h-1 < hammingDist (arc p) z ∧ hammingDist (arc p) z < n-(h-1))
  have ch (a b : Fin n) : (a,b)∈S ↔ hammingDist (arc (a,b)) z=h := by
    simp only [S,mem_filter,mem_univ,true_and]
    omega
  have no_diag (a : Fin n) : (a,a)∉S := by
    intro e
    have e' := (ch a a).mp e
    rw [arc_diag] at e'
    change ones z=h at e'
    omega
  have swap {a b : Fin n} (e : a≠b) : (a,b)∈S ↔ (b,a)∈S := by
    rw [ch,ch]
    have := swap_dist_sum a b e z
    omega
  have forward (a b : Fin n) (ab : a<b) : (a,b)∈S ↔ W a+R=W b := by
    rw [ch]
    have dw := HammingIntervals.block_distance hp z ab.le
    change (hammingDist (HammingIntervals.block a b 0) z : ℤ) =
      HammingIntervals.weight z + (heightAt hp z b - heightAt hp z a) at dw
    change hammingDist (HammingIntervals.orderedArc a b) z=h ↔ _
    rw [HammingIntervals.orderedArc,if_pos ab.le]
    rw [translate,translate] at dw
    have w : (ones z:ℤ)=HammingIntervals.weight z := HammingIntervals.zero_weight z
    omega
  have left : S.filter (fun p=>p.1<p.2) = middleIncreasing W R := by
    ext ⟨a,b⟩
    simp only [middleIncreasing,mem_filter,mem_univ,true_and]
    by_cases ab : a<b
    · exact ⟨fun h=>⟨ab,(forward a b ab).mp h.1⟩,fun h=>⟨(forward a b ab).mpr h.2,ab⟩⟩
    · simp [ab]
  have halves : (S.filter (fun p=>¬p.1<p.2)).card=(S.filter (fun p=>p.1<p.2)).card := by
    apply card_equiv (Equiv.prodComm (Fin n) (Fin n))
    rintro ⟨a,b⟩
    change ((a,b)∈S.filter _) ↔ ((b,a)∈S.filter _)
    simp only [mem_filter]
    by_cases same : a=b
    · subst b; simp [no_diag]
    · change ((a,b)∈S ∧ ¬a<b) ↔ ((b,a)∈S ∧ b<a)
      rw [swap same]
      exact and_congr_right (fun _ => by rcases lt_or_gt_of_ne same with q|q <;> simp [q,not_lt_of_ge q.le])
  have total := card_filter_add_card_filter_not (s:=S) (fun p=>p.1<p.2)
  rw [halves,left] at total
  change S.card=_
  omega

/-- The volume correction for a translated unbalanced walk counts increasing pairs a<b. -/
theorem sparse_volume_crossing {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hr : 0<R)
    (z : Word n) (hz : ones z+R=h) (W : Fin n→ℕ) (K : ℤ)
    (translate : ∀ i, heightAt hp z i=K+W i) :
    volume n 2 (h-1) z+(middleIncreasing W R).card=1+n*(n-1)/2 := by
  have v := sparse_volume_central (n:=n) (d:=h-1) (by omega) z (by omega)
  rw [sparse_central_count hn hp hr z hz W K translate] at v
  have e : n*(n-1)+n=n*n := by
    calc _ = n*(n-1+1) := by ring
         _ = _ := by rw [show n-1+1=n by omega]
  omega

theorem balanced_volume_collision {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n)
    (hy : ones y=h) :
    volume n 2 (h-1) y + (1+∑ u ∈ visitedHeights (heightAt hp y),
      (visits (heightAt hp y) u).choose 2) = 1+n*(n-1)/2 := by
  have v := twice_volume_add_central hn (show h-1<h by omega) y hy
  rw [balanced_centralCount hn hp y hy,visits_squares] at v
  have e : n*(n-1)+n=n*n := by
    calc _ = n*(n-1+1) := by ring
         _ = _ := by rw [show n-1+1=n by omega]
  omega

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521 HammingFold

private lemma part_count {n : ℕ} (H : Fin n→ℕ) (C : Finset (Fin n)) (u : ℕ) :
    (allAt H u).card=(partAt H C u).card+(partAt H (univ\C) u).card := by
  have lhs : (allAt H u).filter (fun i=>i∈C)=partAt H C u := by
    ext i; simp [allAt,partAt,and_comm]
  have rhs : (allAt H u).filter (fun i=>¬i∈C)=partAt H (univ\C) u := by
    ext i; simp [allAt,partAt,and_comm]
  have eq := card_filter_add_card_filter_not (s:=allAt H u) (fun i=>i∈C)
  rwa [lhs,rhs,eq_comm] at eq

private lemma profile_segments {R : ℕ} (hr : 0<R) (f : ℕ→ℕ) :
    ∑ u ∈ Icc 0 R, f u = f 0+f R+∑ u ∈ Ioo 0 R, f u := by
  have sets : Icc 0 R=insert 0 (insert R (Ioo 0 R)) := by
    ext u
    simp only [mem_Icc,mem_insert,mem_Ioo]
    omega
  rw [sets,sum_insert (by simp [hr.ne]),sum_insert (by simp)]
  omega

/-- Folding a crossing phase of a balanced center weakly increases the actual project volume. -/
theorem volume_after_fold {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hR : 2 ≤ R)
    (y z : Word n) (hy : ones y=h) (hz : ones z+R=h)
    (H : Fin n→ℕ) (C : Finset (Fin n)) (e : Fin n ≃ Fin n) (L K : ℤ)
    (orig : ∀ i, heightAt hp y (e i)=L+H i)
    (post : ∀ i, heightAt hp z i=K+foldedHeight H C R i)
    (cap : ∀ i, H i ≤ R) (bottom : ∃ i, H i=0) (top : ∃ i, H i=R)
    (phases : ∀ u ∈ Ioo 0 R, (partAt H C u).Nonempty ∧ (partAt H (univ\C) u).Nonempty) :
    volume n 2 (h-1) y ≤ volume n 2 (h-1) z := by
  let J := heightAt hp y
  let F (u : ℕ) : ℤ := L+u
  have translate (i : Fin n) : J (e i)=F (H i) := orig i
  have pos (u : ℕ) (hu : u∈Ioo 0 R) :=
    And.intro (card_pos.mpr (phases u hu).1) (card_pos.mpr (phases u hu).2)
  have level (u : ℕ) (hu : u∈Icc 0 R) : ∃ i, H i=u := by
    by_cases z0 : u=0
    · simpa [z0] using bottom
    by_cases zR : u=R
    · simpa [zR] using top
    have inR := (mem_Icc.mp hu).2
    obtain ⟨i,hi⟩ := (phases u (mem_Ioo.mpr (by omega))).1
    exact ⟨i,(mem_filter.mp hi).2⟩
  have visited : visitedHeights J = (Icc 0 R).image F := by
    ext s
    constructor
    · intro sM
      obtain ⟨q,_,rfl⟩ := mem_image.mp sM
      obtain ⟨i,rfl⟩ := e.surjective q
      exact mem_image.mpr ⟨H i,mem_Icc.mpr ⟨Nat.zero_le _,cap i⟩,(translate i).symm⟩
    · intro sM
      obtain ⟨u,hu,rfl⟩ := mem_image.mp sM
      obtain ⟨i,eq⟩ := level u hu
      exact mem_image.mpr ⟨e i,mem_univ _,(translate i).trans (congrArg F eq)⟩
  have corr (u : ℕ) : visits J (F u)=(allAt H u).card := by
    symm
    apply card_equiv e
    intro i
    simp only [allAt,mem_filter,mem_univ,true_and,translate,F]
    omega
  have profile : (∑ u ∈ visitedHeights J, (visits J u).choose 2) =
      ((allAt H 0).card).choose 2+((allAt H R).card).choose 2+
        ∑ u ∈ Ioo 0 R, ((allAt H u).card).choose 2 := by
    rw [visited,sum_image]
    · simp_rw [corr]
      exact profile_segments (by omega) _
    · intro a _ b _ eq
      change L+(a:ℤ)=L+(b:ℤ) at eq
      omega
  have boundY (i : Fin n) : L ≤ heightAt hp y i ∧ heightAt hp y i ≤ L+R := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [orig]; have := cap j; omega
  have minY : ∃ i, heightAt hp y i=L := by
    obtain ⟨i,hi⟩ := bottom; exact ⟨e i,by simp [orig,hi]⟩
  have maxY : ∃ i, heightAt hp y i=L+R := by
    obtain ⟨i,hi⟩ := top; exact ⟨e i,by simp [orig,hi]⟩
  have count (u : ℕ) : visits (heightAt hp y) (L+u)=(allAt H u).card := corr u
  have q := balanced_folded_count hn hp y hy hR L boundY minY maxY
    (fun u=>(partAt H C u).card) (fun u=>(partAt H (univ\C) u).card) pos
    (fun u _=>(count u).trans (part_count H C u))
  dsimp only at q
  simp only [count] at q
  have f := folded_pair_upper (by omega : 0<R) H C cap
  have yv := balanced_volume_collision hn hp y hy
  have zv := sparse_volume_crossing hn hp (by omega : 0<R) z hz _ K post
  change volume n 2 (h-1) y + (1+∑ u ∈ visitedHeights J, (visits J u).choose 2)=_ at yv
  rw [profile] at yv
  omega

end HammingCardinality

namespace HammingFold
open Finset HammingIntervals

def foldWord {n : ℕ} (s : Fin n) (y : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i<s then y i else 1-y i

def ascending {n : ℕ} (s : Fin n) := univ.filter (fun i : Fin n => i<s)

lemma change_increment (z : Fin 2) : increment (1-z) = -increment z := by fin_cases z <;> decide

lemma exact_step {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) {k : ℕ} (hk : k<n) :
    walk hn y (k+1) = walk hn y k + increment (y ⟨k,hk⟩) := by
  unfold walk; rw [sum_range_succ]; simp [Nat.mod_eq_of_lt hk]

lemma folded_walk {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2) (s : Fin n) (k : ℕ) (hk : k≤n) :
    walk hn (foldWord s y) k =
      if k<s.val then walk hn y k else 2*walk hn y s.val - walk hn y k := by
  induction k with
  | zero =>
    by_cases pos : 0<s.val
    · simp [pos,walk]
    · have eq : s.val=0 := by omega
      simp [eq,walk]
  | succ k ih =>
    have kn : k<n := by omega
    rw [exact_step hn (foldWord s y) kn,ih kn.le,exact_step hn y kn]
    change (if k < s.val then _ else _) + increment
      (if (⟨k,kn⟩ : Fin n) < s then y ⟨k,kn⟩ else 1-y ⟨k,kn⟩) = _
    by_cases ks : k < s.val
    · have less : (⟨k,kn⟩ : Fin n) < s := ks
      rw [if_pos ks,if_pos less]
      by_cases k1 : k+1 < s.val
      · rw [if_pos k1]
      · have eq : k+1=s.val := by omega
        have edge := exact_step hn y kn
        rw [eq] at edge
        rw [if_neg k1]; omega
    · have ge : ¬ (⟨k,kn⟩ : Fin n) < s := ks
      rw [if_neg ks,if_neg ge,change_increment,if_neg (show ¬ k+1<s.val by omega)]
      ring

lemma folded_weight {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (y : Fin n→Fin 2)
    (hy : weight y=h) (s : Fin n) (height : walk hp y s.val=R) :
    weight (foldWord s y) + R = h := by
  have both := folded_walk hp y s n le_rfl
  rw [if_neg (by omega),height,net_weight hp y,net_weight hp (foldWord s y),hy] at both
  omega

lemma folded_at {n R : ℕ} (hp : 0<n) (y : Fin n→Fin 2) (s : Fin n)
    (height : walk hp y s.val=R) (bounded : ∀ i : Fin n, 0≤walk hp y i.val ∧ walk hp y i.val≤R)
    (i : Fin n) :
    walk hp (foldWord s y) i.val =
      (foldedHeight (fun j : Fin n => (walk hp y j.val).toNat) (ascending s) R i : ℕ) := by
  rw [folded_walk hp y s _ i.isLt.le]
  simp only [foldedHeight,ascending,mem_filter,mem_univ,true_and,height]
  have b := bounded i
  by_cases cut : i<s
  · rw [if_pos cut, if_pos (show i.val<s.val from cut)]
    omega
  · rw [if_neg cut, if_neg (show ¬ i.val<s.val from cut)]
    omega

lemma attain_interval (W : ℕ → ℤ) (step : ∀ j, W (j+1)≤W j+1) (u : ℤ) (a len : ℕ)
    (start : W a≤u) (finish : u≤W (a+len)) :
    ∃ k, a≤k ∧ k≤a+len ∧ W k=u := by
  induction len with
  | zero => exact ⟨a,le_rfl,by omega,by simpa using le_antisymm start (by simpa using finish)⟩
  | succ len ih =>
    by_cases arrived : u≤W (a+len)
    · obtain ⟨k,lo,hi,eq⟩ := ih arrived; exact ⟨k,lo,by omega,eq⟩
    · have b := step (a+len)
      have eq : W (a+(len+1))=u := by
        rw [←Nat.add_assoc] at finish ⊢
        omega
      exact ⟨a+(len+1),by omega,le_rfl,eq⟩

lemma visits_both {n R : ℕ} (hn : 0<n) (y : Fin n→Fin 2) (s : Fin n)
    (top : walk hn y s.val = R) (closed : walk hn y n = 0) (u : ℕ) (hu : u ∈ Ioo 0 R) :
    let H (i : Fin n) := (walk hn y i.val).toNat
    0<(partAt H (ascending s) u).card ∧ 0<(partAt H (univ\ascending s) u).card := by
  have steps := walk_step hn y
  obtain ⟨pos,lt⟩ := mem_Ioo.mp hu
  have zero : walk hn y 0 = 0 := by simp [walk]
  have first := attain_interval (walk hn y) (fun j=>by have := steps j; omega) u 0 s.val
    (by rw [zero]; positivity) (by simpa [top] using (show (u:ℤ)≤R by omega))
  have last := attain_interval (fun j=> -walk hn y j) (fun j=>by have := steps j; omega)
    (-(u:ℤ)) s.val (n-s.val) (by omega)
    (by rw [Nat.add_sub_of_le s.isLt.le,closed]; omega)
  obtain ⟨a,_,au,eqA⟩ := first
  obtain ⟨b,sb,bu,eqB⟩ := last
  have as' : a<s.val := by
    by_contra! bad
    have ae : a=s.val := by omega
    rw [ae,top] at eqA
    omega
  have bn : b<n := by
    by_contra! bad
    have be : b=n := by omega
    rw [be,closed] at eqB
    omega
  let i : Fin n := ⟨a,by omega⟩
  let j : Fin n := ⟨b,bn⟩
  have si : i<s := as'
  have sj : ¬ j<s := by change ¬ b<s.val; omega
  refine ⟨card_pos.mpr ⟨i,?_⟩,card_pos.mpr ⟨j,?_⟩⟩
  · simp only [partAt,ascending,mem_filter,mem_univ,true_and,si]
    change (walk hn y a).toNat=u; omega
  · simp only [partAt,ascending,mem_filter,mem_univ,true_and,mem_sdiff,sj,not_false_eq_true]
    change (walk hn y b).toNat=u; omega

end HammingFold

namespace HammingCardinality
open Finset OMA.S_mo_491521 HammingIntervals HammingFold

/-- At radius just below half the length, folding a balanced path at a maximum of height
at least two weakly increases the number of admissible words in the Hamming ball. -/
theorem volume_anchored_fold {n h R : ℕ} (hn : n=2*h) (hp : 0<n) (hR : 2 ≤ R)
    (y : Word n) (hy : ones y=h) (s : Fin n) (top : walk hp y s.val=R)
    (bounded : ∀ i : Fin n, 0 ≤ walk hp y i.val ∧ walk hp y i.val ≤ R) :
    volume n 2 (h-1) y ≤ volume n 2 (h-1) (foldWord s y) := by
  let H (i : Fin n) := (walk hp y i.val).toNat
  have w : weight y=h := by rw [←zero_weight]; exact_mod_cast hy
  have hz := folded_weight hn hp y w s top
  have w' : (ones (foldWord s y):ℤ)=weight (foldWord s y) := zero_weight _
  have lift (i : Fin n) : (H i : ℤ)=walk hp y i.val :=
    Int.toNat_of_nonneg (bounded i).1
  have closed : walk hp y n=0 := by rw [net_weight hp y,w]; omega
  apply volume_after_fold hn hp hR y (foldWord s y) hy (by omega) H (ascending s)
    (Equiv.refl _) 0 0
  · intro i; change walk hp y i.val=0+(H i:ℤ); rw [zero_add,lift]
  · intro i; simpa only [zero_add,heightAt] using folded_at hp y s top bounded i
  · intro i; have := lift i; have := (bounded i).2; omega
  · exact ⟨⟨0,hp⟩,by simp [H,walk]⟩
  · exact ⟨s,by have := lift s; omega⟩
  · intro u hu
    obtain ⟨a,b⟩ := visits_both hp y s top closed u hu
    exact ⟨card_pos.mp a,card_pos.mp b⟩

end HammingCardinality

namespace HammingFold
open Finset HammingCardinality

def sameUp {n : ℕ} (H : Fin n → ℤ) :=
  (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ H p.1=H p.2)

lemma same_count {n : ℕ} (H : Fin n → ℤ) :
    (sameUp H).card = ∑ u ∈ visitedHeights H, (visits H u).choose 2 := by
  let S := (univ : Finset (Fin n × Fin n)).filter (fun p => H p.1=H p.2)
  let L := S.filter (fun p => p.1 < p.2)
  let D := S.filter (fun p => p.1=p.2)
  let G := S.filter (fun p => p.2 < p.1)
  have d : D = (univ : Finset (Fin n)).diag := by ext p; simp [D,S,Finset.mem_diag]; aesop
  have ec : D.card=n := by rw [d]; simp
  have e : G.card=L.card := by
    apply card_equiv (Equiv.prodComm (Fin n) (Fin n))
    rintro ⟨a,b⟩
    change ((a,b)∈G) ↔ ((b,a)∈L)
    simp [G,L,S,eq_comm]
  have ltpart : L=sameUp H := by ext p; simp [L,S,sameUp,and_comm]
  have rg : S.filter (fun p=>¬p.1<p.2) = D∪G := by
    ext p
    simp only [D,G,mem_union,mem_filter]
    by_cases h : p∈S <;> simp [h]
    omega
  have disj : Disjoint D G := by
    rw [Finset.disjoint_left]; intro p hp hq
    obtain ⟨_,eq⟩ := mem_filter.mp hp
    have lt := (mem_filter.mp hq).2
    change p.1=p.2 at eq
    change p.2<p.1 at lt
    omega
  have total := card_filter_add_card_filter_not (s:=S) (fun p=>p.1<p.2)
  rw [rg,card_union_of_disjoint disj,ec,e] at total
  have hs : S.card=n+2*∑ u ∈ visitedHeights H, (visits H u).choose 2 :=
    (equal_pairs_count H).trans (visits_squares H)
  change L.card+(n+L.card)=S.card at total
  rw [ltpart] at total
  omega

def altPre {n : ℕ} (i : Fin n) : ℤ := (i.val%2 : ℕ)
def altPost {n : ℕ} (i : Fin n) : ℕ := if i.val=0 then 0 else 2-i.val%2

lemma alternating_budget {n h : ℕ} (hn : n=2*h) (hp : 0<n) :
    (middleIncreasing (@altPost n) 1).card ≤ 1+(sameUp (@altPre n)).card := by
  let D := middleIncreasing (@altPost n) 1
  let L := sameUp (@altPre n)
  let T := ({()} : Finset Unit).disjSum L
  let prev (j : Fin n) : Fin n := ⟨j.val-1, by omega⟩
  let next (j : Fin n) : Fin n := ⟨(j.val+1)%n, Nat.mod_lt _ hp⟩
  let f (p : Fin n × Fin n) : Unit ⊕ (Fin n × Fin n) :=
    if p.1.val=0 then (if p.2.val=1 then .inl () else .inr (p.1,prev p.2))
    else .inr (p.1,next p.2)
  have shape {i j : Fin n} (hit : (i,j)∈D) :
      i<j ∧ ((i.val=0 ∧ j.val%2=1) ∨ (i.val%2=1 ∧ j.val%2=0 ∧ j.val+1<n)) := by
    obtain ⟨lt,step⟩ := (mem_filter.mp hit).2
    change i<j at lt
    change altPost i+1=altPost j at step
    unfold altPost at step
    split_ifs at step <;> omega
  have encoded {i j : Fin n} (hit : (i,j)∈D) : f (i,j)∈T := by
    obtain ⟨lt,types⟩ := shape hit
    by_cases zero : i.val=0
    · by_cases one : j.val=1
      · simp [f,zero,one,T]
      · simp only [f,zero,one,if_true,if_false,T,inr_mem_disjSum,L,sameUp,mem_filter,mem_univ,true_and]
        change i.val<j.val-1 ∧ ((i.val%2 : ℕ):ℤ)=(((j.val-1)%2 : ℕ):ℤ)
        omega
    · obtain ⟨odd,even,bound⟩ : i.val%2=1 ∧ j.val%2=0 ∧ j.val+1<n := by omega
      simp only [f,zero,if_false,T,inr_mem_disjSum,L,sameUp,mem_filter,mem_univ,true_and]
      have val : (next j).val=j.val+1 := Nat.mod_eq_of_lt bound
      change i.val<(next j).val ∧ ((i.val%2 : ℕ):ℤ)=(((next j).val%2 : ℕ):ℤ)
      rw [val]; omega
  have unique {i j a b : Fin n} (p : (i,j)∈D) (q : (a,b)∈D) (eq : f (i,j)=f (a,b)) :
      (i,j)=(a,b) := by
    obtain ⟨ij,hh⟩ := shape p
    obtain ⟨ab,gg⟩ := shape q
    by_cases iz : i.val=0 <;> by_cases az : a.val=0
    · by_cases j1 : j.val=1 <;> by_cases b1 : b.val=1 <;> simp [f,iz,az,j1,b1] at eq
      · exact congrArg₂ Prod.mk (Fin.ext (by omega : i.val=a.val)) (Fin.ext (by omega : j.val=b.val))
      · obtain ⟨eqI,eqJ⟩ := eq
        have := congrArg Fin.val eqJ
        change j.val-1=b.val-1 at this
        exact congrArg₂ Prod.mk eqI (Fin.ext (by omega : j.val=b.val))
    · by_cases j1 : j.val=1 <;> simp [f,iz,az,j1] at eq
      have := congrArg Fin.val eq.1
      omega
    · by_cases b1 : b.val=1 <;> simp [f,iz,az,b1] at eq
      have := congrArg Fin.val eq.1
      omega
    · simp [f,iz,az] at eq
      obtain ⟨ei,ej⟩ := eq
      have v := congrArg Fin.val ej
      change (j.val+1)%n=(b.val+1)%n at v
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
      exact congrArg₂ Prod.mk ei (Fin.ext (by omega : j.val=b.val))
  have H : D.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,j⟩ ok; exact encoded ok
    · rintro ⟨i,j⟩ p ⟨a,b⟩ q eq; exact unique p q eq
  simpa [T,L,D] using H
end HammingFold

namespace HammingFold
open Finset HammingIntervals HammingCardinality OMA.S_mo_491521

lemma walk_alternates {n : ℕ} (hn : 0<n) (y : Fin n → Fin 2)
    (bound : ∀ i : Fin n, 0 ≤ walk hn y i.val ∧ walk hn y i.val ≤ 1)
    (i : Fin n) : walk hn y i.val = (i.val%2 : ℕ) := by
  have aux (k : ℕ) (hk : k<n) : walk hn y k = (k%2 : ℕ) := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      have old := ih (by omega)
      have val := walk_step hn y k
      have b := bound ⟨k+1,hk⟩
      change 0≤walk hn y (k+1) ∧ walk hn y (k+1)≤1 at b
      omega
  exact aux i.val i.isLt

lemma alternating_volume {n h : ℕ} (hn : n=2*h) (hp : 0<n) (y : Word n) (hy : ones y=h)
    (bound : ∀ i : Fin n, 0≤walk hp y i.val ∧ walk hp y i.val≤1)
    (s : Fin n) (hs : s.val=1) :
    volume n 2 (h-1) y ≤ volume n 2 (h-1) (foldWord s y) := by
  have pre (i : Fin n) : heightAt hp y i=altPre i := walk_alternates hp y bound i
  have height : walk hp y s.val=1 := by rw [walk_alternates hp y bound s,hs]; decide
  have weightEq : weight y=h := (zero_weight y).symm.trans (by exact_mod_cast hy)
  have fw := folded_weight (R:=1) hn hp y weightEq s height
  have hz : ones (foldWord s y)+1=h := by
    have w : (ones (foldWord s y):ℤ)=weight (foldWord s y) := zero_weight _
    omega
  have post (i : Fin n) : heightAt hp (foldWord s y) i=0+(altPost i:ℤ) := by
    have eq := folded_at (R:=1) hp y s height bound i
    change walk hp (foldWord s y) i.val=_
    rw [eq,zero_add]
    congr 1
    unfold foldedHeight ascending altPost
    simp only [mem_filter,mem_univ,true_and]
    rw [walk_alternates hp y bound i]
    by_cases z : i.val=0
    · have lt : i<s := by change i.val<s.val; omega
      simp [lt,z]
    · have ge : ¬ i<s := by change ¬ i.val<s.val; omega
      simp only [ge,z,if_false,Nat.mul_one,Int.toNat_natCast]
  have B := alternating_budget hn hp
  rw [same_count] at B
  have replaced : heightAt hp y = @altPre n := funext pre
  have old := balanced_volume_collision hn hp y hy
  rw [replaced] at old
  have after := sparse_volume_crossing (R:=1) hn hp (by decide) (foldWord s y) hz altPost 0 post
  omega
end HammingFold

/-! Cyclic rotation, extrema selection, and transfer to the original one- or two-edge Hamming-ball move.
Hailin Wang, MathOverflow 491521. The final count uses the official R2 gain/loss formulation
and the audited exchange equivalence in Geometry. -/


namespace HammingCardinality
open Finset OMA.S_mo_491521

def rotateWord {n : ℕ} (r : Fin n) (x : Word n) : Word n :=
  fun i=>x (r+i)

private theorem arc_sub {n : ℕ} (a b i : Fin n) :
    arc (a,b) i = if (i-a)<(b-a) then 1 else 0 := by
  have form (x : Fin n) : (x-a).val = if a≤x then x.val-a.val else n+x.val-a.val := by
    split
    · exact Fin.sub_val_of_le (by assumption)
    · exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge (by assumption))
  simp only [arc,ite_apply,slice]
  change (if a≤b then (if a ≤ i ∧ i<b then 1-0 else 0) else (if b ≤ i ∧ i<a then 1-1 else 1)) =
    if (i-a).val < (b-a).val then 1 else 0
  rw [form,form]
  split_ifs <;> first | rfl | omega

lemma rotate_arc {n : ℕ} [NeZero n] (r a b : Fin n) :
    rotateWord r (arc (a,b)) = arc (a-r,b-r) := by
  funext i
  rw [rotateWord,arc_sub,arc_sub]
  have u : r+i-a=i-(a-r) := by abel
  have v : b-a=(b-r)-(a-r) := by abel
  rw [u,v]

lemma rotate_twice {n : ℕ} [NeZero n] (r : Fin n) (x : Word n) :
    rotateWord (-r) (rotateWord r x)=x := by
  funext i
  change x (r+(-r+i))=x i
  rw [←add_assoc,add_neg_cancel,zero_add]

lemma rotate_two {n : ℕ} [NeZero n] (r : Fin n) (x : Word n) (hx : jumps x≤2) :
    jumps (rotateWord r x)≤2 := by
  have hn : 0<n := NeZero.pos n
  have C := classification hn
  obtain ⟨p,hp,e⟩ := C.2.2 hx
  rw [←e]
  rcases p with s|⟨a,b⟩
  · change jumps (fun _ : Fin n=>s)≤2
    simp [jumps]
  · change jumps (rotateWord r (arc (a,b))) ≤ 2
    rw [rotate_arc]
    have good : valid (Sum.inr (a-r,b-r) : Fin 2 ⊕ Pair n) := by
      change a-r ≠ b-r
      intro e
      exact hp (sub_left_inj.mp e)
    exact C.1 (show Sum.inr (a-r,b-r) ∈ {t | valid t} from good)

lemma rotate_hamming {n : ℕ} [NeZero n] (r : Fin n) (x y : Word n) :
    hammingDist (rotateWord r x) (rotateWord r y)=hammingDist x y := by
  unfold hammingDist
  apply card_equiv (Equiv.addLeft r)
  intro i
  change (i ∈ univ.filter (fun j=>x (r+j) ≠ y (r+j))) ↔ (r+i) ∈ univ.filter (fun j=>x j ≠ y j)
  simp

theorem rotate_volume_two {n : ℕ} [NeZero n] (r : Fin n) (d : ℕ) (y : Word n) :
    volume n 2 d (rotateWord r y)=volume n 2 d y := by
  let E : Word n ≃ Word n := ⟨rotateWord r,rotateWord (-r),rotate_twice r,
    fun x=>by simpa using rotate_twice (-r) x⟩
  symm
  unfold volume
  apply card_equiv E
  intro x
  change (x∈univ.filter _) ↔ rotateWord r x∈univ.filter _
  simp only [mem_filter,mem_univ,true_and,rotate_hamming]
  constructor
  · exact fun ⟨a,b⟩=>⟨rotate_two r x a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨by simpa [rotate_twice] using rotate_two (-r) (rotateWord r x) a,b⟩

lemma rotate_walk {n : ℕ} (hn : 0<n) (r : Fin n) (y : Word n) (k : ℕ) :
    HammingIntervals.walk hn (rotateWord r y) k =
      HammingIntervals.walk hn y (r.val+k)-HammingIntervals.walk hn y r.val := by
  unfold HammingIntervals.walk
  rw [sum_range_add,add_sub_cancel_left]
  apply sum_congr rfl
  intro i _
  have eq : r+(⟨i%n,Nat.mod_lt _ hn⟩ : Fin n)=⟨(r.val+i)%n,Nat.mod_lt _ hn⟩ := by
    apply Fin.ext
    exact Nat.add_mod_mod ..
  simp only [rotateWord,eq]

end HammingCardinality
namespace HammingCardinality
open Finset
open HammingIntervals (walk weight increment)

private theorem lifted_add {n : ℕ} {W : ℕ → ℤ} (period : ∀ j, W (j+n)=W j) (a b : Fin n) :
    W (a.val+b.val)=W (a+b).val := by
  change W (a.val+b.val)=W ((a.val+b.val)%n)
  by_cases small : a.val+b.val < n
  · rw [Nat.mod_eq_of_lt small]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have p := period (a.val+b.val-n)
    rw [show a.val+b.val-n+n=a.val+b.val by omega] at p
    exact p

private theorem edge_value {n : ℕ} (hp : 0 < n) (y : Word n) (i : Fin n) :
    walk hp y (i.val+1)=walk hp y i.val+increment (y i) := by
  unfold walk; rw [sum_range_succ]; simp [Nat.mod_eq_of_lt i.isLt]

/-- Normalize by a chosen global minimum and a global maximum, and retain which original
linear change edges are eligible. In the normalized word the cut is the index b−a. -/
theorem choose_fold_extrema {m h : ℕ} (hn : m+1=2*h) (y : Word (m+1)) (hy : weight y=h) :
    ∃ (a b : Fin (m+1)) (R : ℕ), a ≠ b ∧ 0 < R ∧ (R=1 → (b-a).val=1) ∧ weight (rotateWord a y)=h ∧
      walk (by omega : 0 < m+1) (rotateWord a y) (b-a).val=R ∧
      (∀ i : Fin (m+1), 0 ≤ walk (by omega : 0 < m+1) (rotateWord a y) i.val ∧
          walk (by omega : 0 < m+1) (rotateWord a y) i.val ≤ R) ∧
      (∀ e : Fin m, e.succ=a ∨ e.succ=b → y e.castSucc≠y e.succ) := by
  have hp : 0 < m+1 := by omega
  let W := walk hp y
  let T := (univ : Finset (Fin (m+1))).image (fun i=>W i.val)
  have ne : T.Nonempty := ⟨W 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  obtain ⟨a,_,ha⟩ := mem_image.mp (T.min'_mem ne)
  obtain ⟨b,_,hb⟩ := mem_image.mp (T.max'_mem ne)
  change W a.val=T.min' ne at ha
  change W b.val=T.max' ne at hb
  have bounds (i : Fin (m+1)) : W a.val ≤ W i.val ∧ W i.val ≤ W b.val := by
    have mem : W i.val∈T := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [ha,hb]
    exact ⟨T.min'_le _ mem,T.le_max' _ mem⟩
  have period (k : ℕ) : W (k+(m+1))=W k := by
    dsimp only [W]; rw [HammingIntervals.walk_period,hy]; omega
  have boundsN (i : ℕ) (hi : i ≤ m+1) : W a.val ≤ W i ∧ W i ≤ W b.val := by
    by_cases inside : i < m+1
    · exact bounds ⟨i,inside⟩
    · have eq : i=0+(m+1) := by omega
      rw [eq,period]
      exact bounds (⟨0,hp⟩ : Fin (m+1))
  have lt : W a.val < W b.val := by
    have x := boundsN 0 (by omega)
    have z := boundsN 1 (by omega)
    have j := HammingIntervals.walk_step hp y 0
    change W 1=W 0+1 ∨ W 0=W 1+1 at j
    omega
  let R := (W b.val-W a.val).toNat
  have rangeHeight : (R:ℤ)=W b.val-W a.val := by dsimp [R]; omega
  have weightR : weight (rotateWord a y)=h := by
    have c := HammingIntervals.net_weight hp (rotateWord a y)
    rw [rotate_walk] at c
    change W (a.val+(m+1))-W a.val=(m+1:ℕ)-2*weight (rotateWord a y) at c
    rw [period] at c
    omega
  let q : Fin (m+1) := ⟨1,by omega⟩
  let B := if R=1 then a+q else b
  have peak : W B.val=W b.val := by
    by_cases one : R=1
    · rw [show B=a+q by simp [B,one],←lifted_add period a q]
      have follow := HammingIntervals.walk_step hp y a.val
      change W (a.val+1)=W a.val+1 ∨ W a.val=W (a.val+1)+1 at follow
      have next := boundsN (a.val+1) (by omega)
      change W (a.val+1)=W b.val
      omega
    · simp [B,one]
  have ab : a≠B := by intro e; rw [←e] at peak; omega
  have cut_one (one : R=1) : (B-a).val=1 := by
    rw [show B=a+q by simp [B,one],show a+q-a=q by abel]
  refine ⟨a,B,R,ab,by omega,cut_one,weightR,?_,?_,?_⟩
  · rw [rotate_walk]
    change W (a.val+(B-a).val)-W a.val=_
    rw [lifted_add period a (B-a),show a+(B-a)=B by abel,peak,rangeHeight]
  · intro j
    rw [rotate_walk]
    have values := bounds (a+j)
    change 0 ≤ W (a.val+j.val)-W a.val ∧ W (a.val+j.val)-W a.val ≤ _
    rw [lifted_add period]
    omega
  · intro e he equal
    have prev := edge_value hp y e.castSucc
    have next := edge_value hp y e.succ
    rw [equal] at prev
    change W (e.val+1)=W e.val+increment (y e.succ) at prev
    change W (e.val+1+1)=W (e.val+1)+increment (y e.succ) at next
    have low := boundsN e.val (by omega)
    have high := boundsN (e.val+1+1) (by omega)
    rcases he with he|he
    · have middle : W (e.val+1)=W a.val := congrArg (fun i : Fin (m+1)=>W i.val) he
      unfold HammingIntervals.increment at prev next
      split_ifs at prev next <;> omega
    · have middle : W (e.val+1)=W b.val := (congrArg (fun i : Fin (m+1)=>W i.val) he).trans peak
      unfold HammingIntervals.increment at prev next
      split_ifs at prev next <;> omega

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521

/-- Linear changes induced by toggling either side of two distinct cyclic cut vertices. -/
def foldCuts {m : ℕ} (a b : Fin (m+1)) : Finset (Fin m) :=
  univ.filter (fun i=>i.succ=a ∨ i.succ=b)

lemma arc_edges {m : ℕ} (a b : Fin (m+1)) (ab : a≠b) (i : Fin m) :
    arc (a,b) i.castSucc ≠ arc (a,b) i.succ ↔ i∈foldCuts a b := by
  have h : a.val ≠ b.val := fun g => ab (Fin.ext g)
  simp only [foldCuts,mem_filter,mem_univ,true_and,arc]
  rcases lt_or_gt_of_ne ab with less|less
  · simp only [less.le,if_true,Fin.ext_iff,Fin.val_succ]
    change (if a.val ≤ i.val ∧ i.val < b.val then (1:Fin 2)-0 else 0) ≠
      (if a.val ≤ i.val+1 ∧ i.val+1 < b.val then 1-0 else 0) ↔ _
    split_ifs <;> simp only [sub_zero,ne_eq,one_ne_zero,zero_ne_one,not_false_eq_true,not_true_eq_false,
      true_iff,false_iff] <;> omega
  · simp only [not_le.mpr less,if_false,Fin.ext_iff,Fin.val_succ]
    change (if b.val ≤ i.val ∧ i.val < a.val then (1:Fin 2)-1 else 1) ≠
      (if b.val ≤ i.val+1 ∧ i.val+1 < a.val then 1-1 else 1) ↔ _
    split_ifs <;> simp only [sub_self,ne_eq,one_ne_zero,zero_ne_one,not_false_eq_true,not_true_eq_false,
      true_iff,false_iff] <;> omega

lemma foldCuts_size {m : ℕ} (a b : Fin (m+1)) (ab : a≠b) :
    0 < (foldCuts a b).card ∧ (foldCuts a b).card ≤ 2 := by
  have g (z : Fin (m+1)) (hz : 0 < z.val) : ∃ e : Fin m, e.succ=z := by
    let e : Fin m := ⟨z.val-1,by omega⟩
    exact ⟨e,Fin.ext (by change z.val-1+1=z.val; omega)⟩
  constructor
  · apply card_pos.mpr
    by_cases a0 : 0 < a.val
    · obtain ⟨e,he⟩ := g a a0
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl he⟩⟩
    · have av : a.val ≠ b.val := fun p=>ab (Fin.ext p)
      obtain ⟨e,he⟩ := g b (by omega)
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr he⟩⟩
  · have size : (foldCuts a b).card ≤ ({a,b} : Finset (Fin (m+1))).card := by
      apply card_le_card_of_injOn Fin.succ
      · intro e he
        simpa using (mem_filter.mp he).2
      · exact Fin.succ_injective _ |>.injOn
    simpa [ab] using size

/-- A volume-improving arc toggle at two cyclic direction changes supplies the exact
one- or two-edge witness in reduction R2.H2. A cut at index zero contributes no linear edge. -/
theorem transfer_fold {m k d : ℕ} (y : Word (m+1)) (a b : Fin (m+1)) (ab : a≠b)
    (changes : ∀ e : Fin m, e.succ=a ∨ e.succ=b → y e.castSucc≠y e.succ)
    (better : volume (m+1) k d y ≤ volume (m+1) k d (fun i=>y i+arc (a,b) i)) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ e∈S, y e.castSucc≠y e.succ) ∧ HammingExchange.improves k d y S := by
  obtain ⟨pos,small⟩ := foldCuts_size a b ab
  refine ⟨foldCuts a b,pos,small,fun e he=>changes e (mem_filter.mp he).2,?_⟩
  exact (HammingExchange.improves_iff k d y (foldCuts a b) (arc (a,b)) (arc_edges a b ab)).mpr better

/-- Transport a comparison for the suffix fold of the normalized center to the original
center and apply the exact gain/loss equivalence of the official reduction. -/
theorem transfer_rotated_fold {m d : ℕ} (y : Word (m+1)) (a b : Fin (m+1)) (ab : a≠b)
    (changes : ∀ e : Fin m, e.succ=a ∨ e.succ=b → y e.castSucc≠y e.succ)
    (better : volume (m+1) 2 d (rotateWord a y) ≤ volume (m+1) 2 d (fun i=>if i < b-a then rotateWord a y i else 1-rotateWord a y i)) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ e∈S, y e.castSucc≠y e.succ) ∧ HammingExchange.improves 2 d y S := by
  have neq : b-a≠0 := sub_ne_zero.mpr ab.symm
  have pos : (0 : Fin (m+1)) < b-a := lt_of_le_of_ne (Fin.zero_le _) neq.symm
  have shift := rotate_arc a b a
  rw [sub_self] at shift
  have mask (i : Fin (m+1)) : arc (b,a) (a+i) = if i < b-a then 0 else 1 := by
    have q := congrFun shift i
    change arc (b,a) (a+i) = arc (b-a,0) i at q
    rw [q,arc,if_neg (not_le.mpr pos)]
    have nonnegative : (0 : Fin (m+1)) ≤ i := Fin.zero_le _
    simp [slice,nonnegative]
  have conjugate : rotateWord a (fun i=>y i+arc (b,a) i) =
      (fun i=>if i < b-a then rotateWord a y i else 1-rotateWord a y i) := by
    funext i
    change y (a+i)+arc (b,a) (a+i) = _
    rw [mask]
    by_cases cut : i < b-a
    · simp [cut,rotateWord]
    · simp only [cut,if_false,rotateWord]
      generalize y (a+i)=v
      fin_cases v <;> decide
  apply transfer_fold y b a ab.symm (fun e he=>changes e he.symm)
  rw [← rotate_volume_two a d y,← rotate_volume_two a d (fun i=>y i+arc (b,a) i),conjugate]
  exact better

end HammingCardinality

namespace HammingCardinality
open Finset OMA.S_mo_491521
open HammingIntervals (walk weight)

/-- A proof for the normalized suffix fold produces the exact R2.H2 edge-selection
inequality for every balanced original center of this length and radius. -/
theorem balanced_exchange_of_anchored {m h d : ℕ} (hn : m+1=2*h)
    (anchored : ∀ (z : Word (m+1)) (s : Fin (m+1)) (R : ℕ), 0 < R → (R=1 → s.val=1) →
      weight z=h → walk (by omega : 0 < m+1) z s.val=R →
      (∀ i : Fin (m+1), 0 ≤ walk (by omega : 0 < m+1) z i.val ∧
          walk (by omega : 0 < m+1) z i.val ≤ R) →
      volume (m+1) 2 d z ≤ volume (m+1) 2 d (fun i=>if i < s then z i else 1-z i))
    (y : Word (m+1)) (hy : weight y=h) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ e∈S, y e.castSucc≠y e.succ) ∧ HammingExchange.improves 2 d y S := by
  obtain ⟨a,b,R,ab,pos,one,balanced,high,bounds,change⟩ := choose_fold_extrema hn y hy
  apply transfer_rotated_fold y a b ab change
  exact anchored (rotateWord a y) (b-a) R pos one balanced high bounds

end HammingCardinality

namespace HammingCardinality
open OMA.S_mo_491521 HammingIntervals HammingFold HammingExchange

theorem balanced_middle_exchange {m h : ℕ} (hn : m+1=2*h) (y : Word (m+1))
    (hy : ones y=h) :
    ∃ S : Finset (Fin m), 0<S.card ∧ S.card≤2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves 2 (h-1) y S := by
  have wy : weight y=h := (zero_weight y).symm.trans (by exact_mod_cast hy)
  apply balanced_exchange_of_anchored hn _ y wy
  intro z s R pos one w high bounds
  have hz : ones z=h := by have eq := (zero_weight z).trans w; exact_mod_cast eq
  by_cases small : R=1
  · subst R
    exact alternating_volume hn (by omega) z hz bounds s (one rfl)
  · exact volume_anchored_fold hn (by omega) (by omega) z hz s high bounds

end HammingCardinality

#print axioms HammingCardinality.balanced_middle_exchange
