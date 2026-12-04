import Geometry
import TwoChanges

/-! Alternating-word correlation and an improving exchange at cutoff one below maximum. -/

namespace HammingHighCutoff
open Finset OMA.S_mo_491521 HammingExchange Fin.NatCast

def alternate {n : ℕ} (s : Fin 2) : Word n := fun i => s+(i.val:Fin 2)

lemma alternate_step {m : ℕ} (s : Fin 2) (i : Fin m) :
    alternate s i.succ=alternate s i.castSucc+1 := by
  simp [alternate,Fin.val_succ,add_assoc]

lemma opposite (a b : Fin 2) (ab : a≠b) : b=a+1 := by omega

lemma maximal_iff {m : ℕ} (hm : 0 < m) (x : Word (m+1)) :
    ¬ jumps x ≤ m-1 ↔ ∃ s, x=alternate s := by
  have bound : (changeEdges x).card ≤ m := by simpa using card_le_univ (changeEdges x)
  constructor
  · intro hh
    have all : changeEdges x=univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin,change_count]; omega)
    refine ⟨x 0,?_⟩
    funext i
    induction i using Fin.induction with
    | zero => simp [alternate]
    | succ i ih =>
      have hit : i∈changeEdges x := by rw [all]; exact mem_univ _
      have ne := (mem_filter.mp hit).2
      rw [alternate_step,←ih]
      exact opposite _ _ ne
  · rintro ⟨s,rfl⟩
    have all : changeEdges (alternate (n:=m+1) s)=univ := by
      ext i
      simp [changeEdges,alternate_step]
    rw [←change_count,all,card_univ,Fintype.card_fin]
    omega

def altSign (a b : Fin 2) : ℤ := if a=b then 1 else -1

def corr {n : ℕ} (x : Word n) : ℤ := ∑ i, altSign (alternate 0 i) (x i)

lemma corr_distance {n : ℕ} (x : Word n) :
    corr x=n-2*(hammingDist (alternate 0) x:ℤ) := by
  unfold corr hammingDist
  rw [card_filter]
  push_cast
  have term (i : Fin n) : altSign (alternate 0 i) (x i)=
      1-2*(if alternate 0 i ≠ x i then (1:ℤ) else 0) := by
    by_cases e : alternate 0 i=x i <;> simp [altSign,e]
  simp_rw [term]
  rw [sum_sub_distrib,←mul_sum]
  simp

lemma alternating_complement {n : ℕ} (x : Word n) :
    hammingDist (alternate 0) x + hammingDist (alternate 1) x = n := by
  have eq : flipped (alternate 0) = alternate (n:=n) 1 := by
    funext i; simp [flipped,alternate,add_comm]
  simpa only [eq] using antipodal_length (alternate 0) x

def ball {n : ℕ} (d : ℕ) (x : Word n) := univ.filter (fun z=>hammingDist z x≤d)

lemma same_ball {n d : ℕ} (x y : Word n) : (ball d x).card=(ball d y).card := by
  let t (i : Fin n) := y i-x i
  let F : Word n ≃ Word n := ⟨fun z i=>z i+t i,fun z i=>z i-t i,
    fun z=>by funext i; simp,fun z=>by funext i; simp⟩
  apply card_equiv F
  intro z
  have eq : F x = y := by funext i; change x i+(y i-x i)=y i; abel
  have dd : hammingDist (F z) (F x)=hammingDist z x :=
    hammingDist_comp (fun i v=>v+t i) (fun _ _ _ h=>add_right_cancel h)
  rw [eq] at dd
  simp only [ball,mem_filter,mem_univ,true_and,dd]

def bad {n : ℕ} (d : ℕ) (x : Word n) :=
  (if hammingDist (alternate 0) x≤d then 1 else 0)+(if hammingDist (alternate 1) x≤d then 1 else 0)

lemma high_partition {m d : ℕ} (hm : 0 < m) (x : Word (m+1)) :
    volume (m+1) (m-1) d x+bad d x=(ball d x).card := by
  let B := ball d x
  have total := card_filter_add_card_filter_not (s:=B) (fun z=>jumps z ≤ m-1)
  have left : B.filter (fun z=>jumps z ≤ m-1)=univ.filter (fun z=>jumps z ≤ m-1 ∧ hammingDist z x≤d) := by
    ext z; simp [B,ball,and_comm]
  have right : (B.filter (fun z=>¬ jumps z ≤ m-1)).card=
        (univ.filter (fun s : Fin 2=>hammingDist (alternate s) x≤d)).card := by
    symm
    apply card_nbij alternate
    · intro s hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,
         (maximal_iff hm _).mpr ⟨s,rfl⟩⟩
    · intro s _ t _ eq
      have := congrFun eq 0
      simpa [alternate] using this
    · intro z hz
      obtain ⟨hb,mx⟩ := mem_filter.mp hz
      obtain ⟨s,rfl⟩ := (maximal_iff hm z).mp mx
      exact ⟨s,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩,rfl⟩
  have pair : (univ.filter (fun s : Fin 2=>hammingDist (alternate s) x≤d)).card=bad d x := by
    rw [card_filter, Fin.sum_univ_two]; rfl
  rw [left,right,pair] at total
  exact total

theorem high_volume_mono {m d : ℕ} (hm : 0 < m) (hd : 2*d < m+1) (y z : Word (m+1))
    (score : |corr z| ≤ |corr y|) : volume (m+1) (m-1) d y ≤ volume (m+1) (m-1) d z := by
  have yp := high_partition (d:=d) hm y
  have zp := high_partition (d:=d) hm z
  rw [same_ball y z] at yp
  suffices b : bad d z≤bad d y by omega
  unfold bad
  have a := alternating_complement y
  have b := alternating_complement z
  rw [corr_distance,corr_distance] at score
  rw [abs_le] at score
  rw [abs_eq_max_neg] at score
  rcases le_total (0:ℤ) ((m+1:ℕ)-2*(hammingDist (alternate 0) y:ℤ)) with s|s <;>
    split_ifs <;> omega

end HammingHighCutoff

namespace HammingHighCutoff
open Finset

private lemma on_segment (f : ℕ→ℤ) {a b : ℕ} (ab : a ≤ b)
    (step : ∀ j, a ≤ j → j < b → f j ≤ f (j+1)) : f a ≤ f b := by
  induction b,ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    exact (ih (fun j h h' => step j h (by omega))).trans (step b hb (by omega))

private def repeatAt (s : ℕ→ℤ) (j : ℕ) : Prop := s j=s (j+1)

private lemma neighboring_repeats {m : ℕ} (s : ℕ→ℤ) {a b : ℕ}
    (ab : a<b) (bm : b < m) (ra : repeatAt s a) (rb : repeatAt s b) (opp : s a≠s b) :
    ∃ p q, p<q ∧ q < m ∧ repeatAt s p ∧ repeatAt s q ∧ s p≠s q ∧
      ∀ j, p<j → j<q → ¬repeatAt s j := by
  classical
  let D := (Ioc a b).filter (fun j=>repeatAt s j ∧ s j≠s a)
  have db : b∈D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨ab,le_rfl⟩,rb,opp.symm⟩
  let q := D.min' ⟨b,db⟩
  have dq : q∈D := D.min'_mem _
  obtain ⟨qI,rq,sd⟩ := mem_filter.mp dq
  obtain ⟨aq,qb⟩ := mem_Ioc.mp qI
  let E := (Ico a q).filter (repeatAt s)
  have ea : a∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,aq⟩,ra⟩
  let p := E.max' ⟨a,ea⟩
  have ep : p∈E := E.max'_mem _
  obtain ⟨pI,rp⟩ := mem_filter.mp ep
  obtain ⟨ap,pq⟩ := mem_Ico.mp pI
  have sp : s p=s a := by
    by_contra n
    have aa : a<p := by
      by_contra! z
      exact n (congrArg s (le_antisymm z ap))
    have mem : p∈D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨aa,by omega⟩,rp,n⟩
    have := D.min'_le p mem
    change q≤p at this
    omega
  refine ⟨p,q,pq,by omega,rp,rq,by rw [sp]; exact sd.symm,?_⟩
  intro j pj jq hit
  have ej : j∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,jq⟩,hit⟩
  have := E.le_max' j ej
  change j≤p at this
  omega

/-- A persistent edge of the sign sequence permits a prefix flip, or two persistent edges
enclose a segment of zero total sign. Both possibilities preserve or reduce the linear score. -/
theorem signed_cuts {m : ℕ} (s P : ℕ→ℤ)
    (bits : ∀ j, j ≤ m → s j=1 ∨ s j= -1)
    (start : P 0=0) (next : ∀ j, j ≤ m → P (j+1)=P j+s j)
    (active : ∃ j, j < m ∧ s j=s (j+1)) :
    (∃ j, j < m ∧ s j=s (j+1) ∧ |P (m+1)-2*P (j+1)| ≤ |P (m+1)|) ∨
    ∃ p q, p<q ∧ q < m ∧ s p=s (p+1) ∧ s q=s (q+1) ∧ P (p+1)=P (q+1) := by
  let M (j : ℕ) := 2*P j+s j
  have diff (j : ℕ) (jm : j < m) : M (j+1)=M j+s j+s (j+1) := by
    dsimp only [M]; rw [next j jm.le]; ring
  obtain ⟨a,am,ra⟩ := active
  by_cases other : ∃ b, b < m ∧ repeatAt s b ∧ s a≠s b
  · right
    obtain ⟨b,bm,rb,op⟩ := other
    have pair : ∃ p q, p<q ∧ q < m ∧ repeatAt s p ∧ repeatAt s q ∧ s p≠s q ∧
        ∀ j, p<j → j<q → ¬repeatAt s j := by
      rcases lt_trichotomy a b with ab|rfl|ba
      · exact neighboring_repeats s ab bm ra rb op
      · exact (op rfl).elim
      · exact neighboring_repeats s ba am rb ra op.symm
    obtain ⟨p,q,pq,qm,rp,rq,opq,gap⟩ := pair
    have flat (j : ℕ) (pj : p+1 ≤ j) (jq : j<q) : M (j+1)=M j := by
      have dif := diff j (by omega)
      have b1 := bits j (by omega)
      have b2 := bits (j+1) (by omega)
      have ne : s j≠s (j+1) := gap j (by omega) jq
      omega
    have up := on_segment M (a:=p+1) (b:=q) (by omega) (fun j h k=>(flat j h k).ge)
    have dn := on_segment (fun j=> -M j) (a:=p+1) (b:=q) (by omega)
      (fun j h k=>by rw [flat j h k])
    have pdir : s p=s (p+1) := rp
    have qdir : s q=s (q+1) := rq
    have bp := bits p (by omega)
    have bq := bits q (by omega)
    have rq' := next q (by omega)
    dsimp [M] at up dn
    exact ⟨p,q,pq,qm,rp,rq,by omega⟩
  · left
    refine ⟨a,am,ra,?_⟩
    have same (j : ℕ) (jm : j < m) (rj : s j=s (j+1)) : s a=s j := by
      by_contra bad
      exact other ⟨j,jm,rj,bad⟩
    have monot (j : ℕ) (jm : j < m) :
        (s a=1 → M j ≤ M (j+1)) ∧ (s a= -1 → M (j+1) ≤ M j) := by
      have delta := diff j jm
      have bj := bits j jm.le
      have bk := bits (j+1) (by omega)
      by_cases eq : s j=s (j+1)
      · have := same j jm eq; omega
      · omega
    have atZero : M 0=s 0 := by simp [M,start]
    have atEnd : M m=2*P (m+1)-s m := by simp [M,next m le_rfl]; ring
    have b0 := bits 0 (by omega)
    have bN := bits m le_rfl
    have pre := next a am.le
    have first : M a=2*P (a+1)-s a := by simp [M,pre]; ring
    have latter : M (a+1)=2*P (a+1)+s a := by simp [M,ra]
    rcases bits a am.le with up|dn
    · have lo := on_segment M (a:=0) (b:=a) (by omega) (fun j _ h=>(monot j (by omega)).1 up)
      have hi := on_segment M (a:=a+1) (b:=m) (by omega) (fun j _ h=>(monot j h).1 up)
      rw [atZero,first] at lo; rw [latter,atEnd] at hi
      rw [abs_le,abs_of_nonneg (by omega : 0 ≤ P (m+1))]
      omega
    · have lo := on_segment (fun j=> -M j) (a:=0) (b:=a) (by omega)
        (fun j _ h=>neg_le_neg ((monot j (by omega)).2 dn))
      have hi := on_segment (fun j=> -M j) (a:=a+1) (b:=m) (by omega)
        (fun j _ h=>neg_le_neg ((monot j h).2 dn))
      rw [atZero,first] at lo; rw [latter,atEnd] at hi
      rw [abs_le,abs_of_nonpos (by omega : P (m+1) ≤ 0)]
      omega

end HammingHighCutoff

namespace HammingHighCutoff
open Finset OMA.S_mo_491521 HammingExchange HammingIntervals

def err {n : ℕ} (y : Word n) : Word n := fun i=>y i-alternate 0 i

lemma sign_increment {n : ℕ} (y : Word n) (i : Fin n) :
    altSign (alternate 0 i) (y i)=increment (err y i) := by
  unfold err
  generalize alternate 0 i=u; generalize y i=v
  fin_cases u <;> fin_cases v <;> decide

lemma score_end {n : ℕ} (hp : 0 < n) (y : Word n) :
    corr y=walk hp (err y) n := by
  rw [prefix_formula hp _ n le_rfl]
  simp [corr,sign_increment]

def mask {n : ℕ} (a b : ℕ) (i : Fin n) : Fin 2 :=
  if a ≤ i.val ∧ i.val < b then 1 else 0

lemma score_mask {n : ℕ} (hp : 0 < n) (y : Word n) {a b : ℕ}
    (ab : a ≤ b) (bn : b ≤ n) :
    corr (fun i=>y i+mask a b i)=corr y-2*(walk hp (err y) b-walk hp (err y) a) := by
  rw [prefix_formula hp _ b bn,prefix_formula hp _ a (by omega),←sum_sub_distrib,mul_sum]
  unfold corr
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sign_increment]
  by_cases ia : i.val < a
  · simp [mask,ia,show i.val < b by omega,show ¬a ≤ i.val by omega]
  · have ai : a ≤ i.val := by omega
    by_cases ib : i.val < b
    · simp only [mask,ai,ib,true_and,if_true,ia,if_false,sub_zero]
      generalize alternate 0 i=u; generalize y i=v
      fin_cases u <;> fin_cases v <;> decide
    · simp [mask,ia,ib]

lemma mask_edge {m a b : ℕ} (ab : a < b) (i : Fin m) :
    mask a b i.castSucc ≠ mask a b i.succ ↔ i.val+1=a ∨ i.val+1=b := by
  simp only [mask,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> omega

lemma edge_sign {m : ℕ} (y : Word (m+1)) (i : Fin m) :
    increment (err y i.castSucc)=increment (err y i.succ) ↔ y i.castSucc≠y i.succ := by
  rw [←sign_increment,←sign_increment,alternate_step]
  generalize alternate 0 i.castSucc=u; generalize y i.castSucc=v; generalize y i.succ=w
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- At the cutoff just below the maximum number of jumps, every nonconstant center admits an
exchange at one or two of its own changing edges, at all radii below half the length. -/
theorem high_cutoff_exchange {m d : ℕ} (hm : 0 < m) (hd : 2*d < m+1) (y : Word (m+1))
    (hy : 0 < jumps y) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves (m-1) d y S := by
  have hp : 0 < m+1 := by omega
  let P := walk hp (err y)
  let s (k : ℕ) := increment (err y ⟨k%(m+1),Nat.mod_lt _ hp⟩)
  have sval (i : Fin (m+1)) : s i.val=increment (err y i) := by
    simp [s,Nat.mod_eq_of_lt i.isLt]
  have step (j : ℕ) (_ : j ≤ m) : P (j+1)=P j+s j := Finset.sum_range_succ _ _
  have bits (j : ℕ) (_ : j ≤ m) : s j=1 ∨ s j= -1 := by
    simp only [s,increment]; split <;> decide
  have active (i : Fin m) : s i.val=s (i.val+1) ↔ y i.castSucc≠y i.succ := by
    change s i.castSucc.val=s i.succ.val ↔ _
    rw [sval,sval,edge_sign]
  have nonempty : (changeEdges y).Nonempty := card_pos.mp ((change_count y).symm ▸ hy)
  obtain ⟨i,hi⟩ := nonempty
  have exists_edge : ∃ j, j < m ∧ s j=s (j+1) :=
    ⟨i.val,i.isLt,(active i).mpr (mem_filter.mp hi).2⟩
  have res := signed_cuts s P bits (by simp [P,walk]) step exists_edge
  rcases res with ⟨j,jm,sj,better⟩ | ⟨p,q,pq,qm,sp,sq,equal⟩
  · let a : Fin m := ⟨j,jm⟩
    have cut : y a.castSucc≠y a.succ := (active a).mp sj
    refine ⟨{a},by simp,by simp,?_,?_⟩
    · intro i h; rw [mem_singleton.mp h]; exact cut
    · apply (improves_iff _ _ _ _ (mask 0 (j+1)) ?_).mpr
      · apply high_volume_mono hm hd
        rw [score_mask hp y (by omega) (by omega),score_end hp y]
        simpa [P,walk] using better
      · intro i
        rw [mask_edge (by omega),mem_singleton,Fin.ext_iff]
        change (i.val+1=0 ∨ i.val+1=j+1) ↔ i.val=j
        omega
  · let a : Fin m := ⟨p,by omega⟩
    let b : Fin m := ⟨q,qm⟩
    have ne : a≠b := by intro eq; have h : p=q := congrArg Fin.val eq; omega
    refine ⟨{a,b},by simp,by simp [ne],?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact (active a).mp sp
      · rw [mem_singleton.mp h]; exact (active b).mp sq
    · apply (improves_iff _ _ _ _ (mask (p+1) (q+1)) ?_).mpr
      · apply high_volume_mono hm hd
        rw [score_mask hp y (by omega) (by omega)]
        change walk hp (err y) (p+1)=walk hp (err y) (q+1) at equal
        rw [equal,sub_self,mul_zero,sub_zero]
      · intro i
        rw [mask_edge (by omega),mem_insert,mem_singleton]
        simp only [Fin.ext_iff]
        change (i.val+1=p+1 ∨ i.val+1=q+1) ↔ i.val=p ∨ i.val=q
        omega

end HammingHighCutoff

#print axioms HammingHighCutoff.high_cutoff_exchange
