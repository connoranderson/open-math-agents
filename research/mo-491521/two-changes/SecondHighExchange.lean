import AlternatingExchange

/-! A fixed pair of changing edges works at cutoff two below maximum for every radius below half length. -/

namespace HammingHighCutoff
open Finset OMA.S_mo_491521 HammingExchange

def broken {m : ℕ} (x : Word (m+1)) :=
  univ.filter (fun i : Fin m=>x i.castSucc=x i.succ)

lemma broken_jumps {m : ℕ} (x : Word (m+1)) : (broken x).card+jumps x=m := by
  have c := card_filter_add_card_filter_not (s:=(univ:Finset (Fin m))) (fun i=>x i.castSucc=x i.succ)
  simpa [broken,←change_count,changeEdges] using c

def brokenWord {m : ℕ} (a : Fin (m+1)) (s : Fin 2) : Word (m+1) :=
  fun i=>alternate s i+mask 0 a.val i

lemma brokenWord_edge {m : ℕ} (a : Fin (m+1)) (s : Fin 2) (j : Fin m) :
    brokenWord a s j.castSucc=brokenWord a s j.succ ↔ j.succ=a := by
  simp only [brokenWord,alternate_step,mask,Nat.zero_le,true_and,Fin.val_castSucc,Fin.val_succ,Fin.ext_iff]
  split_ifs <;> omega

private lemma from_changes {m : ℕ} (x y : Word (m+1)) (zero : x 0=y 0)
    (same : ∀ j : Fin m, x j.castSucc=x j.succ ↔ y j.castSucc=y j.succ) : x=y := by
  funext i
  induction i using Fin.induction with
  | zero => exact zero
  | succ j ih => have := same j; omega

lemma brokenWord_injective {m : ℕ} :
    Function.Injective (fun p : Fin (m+1) × Fin 2=>brokenWord p.1 p.2) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ eq
  change brokenWord a s=brokenWord b t at eq
  have tags (j : Fin m) : j.succ=a ↔ j.succ=b := by
    rw [←brokenWord_edge a s,eq,brokenWord_edge]
  have recover {f g : Fin (m+1)} (positive : 0<f.val)
      (same : ∀j : Fin m, j.succ=f ↔ j.succ=g) : f=g := by
    let j : Fin m := ⟨f.val-1,by omega⟩
    have e : j.succ=f := Fin.ext (by change f.val-1+1=f.val; omega)
    exact e.symm.trans ((same j).mp e)
  have ab : a=b := by
    by_cases pa : 0<a.val
    · exact recover pa tags
    by_cases pb : 0<b.val
    · exact (recover pb (fun j=>(tags j).symm)).symm
    exact Fin.ext (by omega)
  subst b
  have bits := congrFun eq 0
  simp [brokenWord,alternate] at bits
  exact Prod.ext rfl bits

lemma high_shell_iff {m : ℕ} (hm : 2 ≤ m) (x : Word (m+1)) :
    ¬jumps x ≤ m-2 ↔ ∃ a s, x=brokenWord a s := by
  have count := broken_jumps x
  constructor
  · intro hx
    have small : (broken x).card≤1 := by omega
    have tag : ∃ a : Fin (m+1), ∀ j : Fin m, x j.castSucc=x j.succ ↔ j.succ=a := by
      by_cases ne : (broken x).Nonempty
      · obtain ⟨p,hp⟩ := ne
        refine ⟨p.succ,fun j=>?_⟩
        constructor
        · intro hj
          have mem : j∈broken x := mem_filter.mpr ⟨mem_univ _,hj⟩
          exact congrArg Fin.succ ((card_le_one.mp small) _ mem _ hp)
        · intro eq; exact Fin.succ_injective _ eq ▸ (mem_filter.mp hp).2
      · exact ⟨0,fun j=>by
          have diff : x j.castSucc≠x j.succ := fun h=>ne ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
          simp [diff]⟩
    obtain ⟨a,tag⟩ := tag
    let s := x 0-mask 0 a.val (0:Fin (m+1))
    refine ⟨a,s,from_changes x _ ?_ (fun j=>(tag j).trans (brokenWord_edge a s j).symm)⟩
    simp [brokenWord,alternate,s]
  · rintro ⟨a,s,rfl⟩
    have small : (broken (brokenWord a s)).card≤1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have h := (brokenWord_edge a s i).mp (mem_filter.mp hi).2
      have g := (brokenWord_edge a s j).mp (mem_filter.mp hj).2
      exact Fin.succ_injective _ (h.trans g.symm)
    omega

lemma broken_dist {m : ℕ} (a : Fin (m+1)) (s : Fin 2) (y : Word (m+1)) :
    hammingDist (brokenWord a s) y=hammingDist (alternate s) (fun i=>y i+mask 0 a.val i) := by
  have e := hammingDist_comp (x:=brokenWord a s) (y:=y)
    (fun i (v:Fin 2)=>v+mask 0 a.val i) (fun i _ _ eq=>add_right_cancel eq)
  have twice : (fun i=>brokenWord a s i+mask 0 a.val i)=alternate s := by
    funext i; change alternate s i+mask 0 a.val i+mask 0 a.val i=alternate s i; omega
  rw [twice] at e
  exact e.symm

theorem lower_partition {m d : ℕ} (hm : 2 ≤ m) (y : Word (m+1)) :
    volume (m+1) (m-2) d y+∑ a : Fin (m+1), bad d (fun i=>y i+mask 0 a.val i)=(ball d y).card := by
  let T := (ball d y).filter (fun z=>¬ jumps z ≤ m-2)
  have tot := card_filter_add_card_filter_not (s:=ball d y) (fun z=>jumps z ≤ m-2)
  have good : (ball d y).filter (fun z=>jumps z ≤ m-2)=univ.filter (fun z=>jumps z ≤ m-2 ∧ hammingDist z y ≤ d) := by
    ext i; simp [ball,and_comm]
  let U := univ.filter (fun p : Fin (m+1) × Fin 2=>hammingDist (brokenWord p.1 p.2) y ≤ d)
  have eq : U.card=T.card := by
    apply card_nbij (fun p=>brokenWord p.1 p.2)
    · intro p hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,
        (high_shell_iff hm _).mpr ⟨p.1,p.2,rfl⟩⟩
    · exact brokenWord_injective.injOn
    · intro x hx
      obtain ⟨inBall,hi⟩ := mem_filter.mp hx
      obtain ⟨a,s,rfl⟩ := (high_shell_iff hm x).mp hi
      exact ⟨(a,s),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp inBall).2⟩,rfl⟩
  have ueq : U.card=∑ a : Fin (m+1), bad d (fun i=>y i+mask 0 a.val i) := by
    unfold U
    rw [card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _
    rw [Fin.sum_univ_two]
    simp only [broken_dist,bad]
  rw [good] at tot
  change volume (m+1) (m-2) d y + T.card=_ at tot
  rwa [←eq,ueq] at tot

lemma lower_volume_mono {m d : ℕ} (hm : 2 ≤ m) (hd : 2*d < m+1) (y z : Word (m+1))
    (point : ∀ a : Fin (m+1), |corr (fun i=>z i+mask 0 a.val i)| ≤
      |corr (fun i=>y i+mask 0 a.val i)|) : volume (m+1) (m-2) d y ≤ volume (m+1) (m-2) d z := by
  have p := lower_partition (d:=d) hm y
  have q := lower_partition (d:=d) hm z
  rw [same_ball y z] at p
  have qle : (∑ a : Fin (m+1), bad d (fun i=>z i+mask 0 a.val i)) ≤
      ∑ a : Fin (m+1), bad d (fun i=>y i+mask 0 a.val i) := by
    apply sum_le_sum
    intro a _
    let c : Word (m+1) := fun i=>y i+mask 0 a.val i
    let b : Word (m+1) := fun i=>z i+mask 0 a.val i
    have yv := high_partition (d:=d) (by omega : 0 < m) c
    have zv := high_partition (d:=d) (by omega : 0 < m) b
    rw [same_ball c b] at yv
    have le := high_volume_mono (by omega) hd c b (point a)
    change bad d b ≤ bad d c
    omega
  omega

end HammingHighCutoff

namespace HammingHighCutoff
open Finset

def foldedPrefix (P : ℕ→ℤ) (a b k : ℕ) : ℤ :=
  P k-2*(P (min k b)-P (min k a))

def admissibleCut (P : ℕ→ℤ) (k : ℕ) : Prop :=
  P k-P (k-1)=P (k+1)-P k

def contracts (n : ℕ) (P : ℕ→ℤ) (a b : ℕ) : Prop :=
  ∀ i, i ≤ n → |foldedPrefix P a b n-2*foldedPrefix P a b i|  ≤  |P n-2*P i|

def validFold (n : ℕ) (P : ℕ→ℤ) : Prop :=
  ∃ a b, 0 < a ∧ a < b ∧ b < n ∧ admissibleCut P a ∧ admissibleCut P b ∧ contracts n P a b

theorem large_pos_fold {n : ℕ} (P : ℕ→ℤ) (zero : P 0=0)
    (step : ∀ k, k < n → P (k+1)=P k+1 ∨ P k=P (k+1)+1) (high : 3  ≤  P n) : validFold n P := by
  classical
  have reaches : ∃ k, 2 ≤ P k := ⟨n,by omega⟩
  let j := Nat.find reaches
  have jtop : 2 ≤ P j := Nat.find_spec reaches
  have jn : j ≤ n := Nat.find_min' reaches (by omega)
  have small (k : ℕ) (kj : k < j) : P k < 2 := by
    have no := Nat.find_min reaches kj
    omega
  have jp : 0 < j := by
    by_contra! no
    rw [show j=0 by omega,zero] at jtop
    omega
  have jstep := step (j-1) (by omega)
  rw [show j-1+1=j by omega] at jstep
  have below := small (j-1) (by omega)
  have ja : P (j-1)=1 := by omega
  have j2 : 2 ≤ j := by
    by_contra! no
    rw [show j-1=0 by omega,zero] at ja
    omega
  let a := j-1
  have aeq : P a=1 := ja
  have astep := step (a-1) (by dsimp [a]; omega)
  have apos : 0 < a := by dsimp [a]; omega
  have aj : a+1=j := by dsimp [a]; omega
  rw [show a-1+1=a by omega] at astep
  have a0 := small (a-1) (by omega)
  have ac : admissibleCut P a := by unfold admissibleCut; rw [aj]; omega
  let S := (Icc 0 n).filter (fun k=>P k ≤ P n-2)
  have am : a∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  let q := S.max' ⟨a,am⟩
  have qs : q∈S := S.max'_mem _
  have qle := (mem_filter.mp qs).2
  have qn := (mem_Icc.mp (mem_filter.mp qs).1).2
  have aq : a ≤ q := S.le_max' a am
  have after (k : ℕ) (qk : q < k) (kn : k ≤ n) : P n-2 < P k := by
    by_contra! bad
    have mem : k∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,kn⟩,bad⟩
    have lim : k ≤ q := S.le_max' k mem
    omega
  have short : q < n := by
    apply lt_of_le_of_ne qn
    intro e
    rw [e] at qle
    omega
  let b := q+1
  have bq : b=q+1 := rfl
  have bLo := after b (by omega) (by omega)
  have edge := step q short
  rw [←bq] at edge
  have bval : P b=P n-1 := by omega
  have bn : b < n := by
    by_contra! no
    have e : b=n := by omega
    rw [e] at bval; omega
  have next := step b bn
  have after' := after (b+1) (by omega) (by omega)
  have bc : admissibleCut P b := by
    unfold admissibleCut
    rw [show b-1=q by omega]
    omega
  have ab : a < b := by omega
  refine ⟨a,b,apos,ab,bn,ac,bc,?_⟩
  intro i hi
  unfold foldedPrefix
  rw [min_eq_right bn.le,min_eq_right (ab.trans bn).le]
  by_cases ia : i ≤ a
  · rw [min_eq_left (ia.trans ab.le),min_eq_left ia,sub_self,mul_zero,sub_zero]
    have limit := small i (by omega)
    rw [abs_le,abs_of_nonneg (by omega : 0  ≤  P n-2*P i)]
    omega
  · by_cases ib : i ≤ b
    · rw [min_eq_left ib,min_eq_right (by omega)]
      have e : P n-2*(P b-P a)-2*(P i-2*(P i-P a))= -(P n-2*P i) := by omega
      rw [e,abs_neg]
    · rw [min_eq_right (by omega),min_eq_right (by omega)]
      have limit := after i (by omega) hi
      rw [abs_le,abs_of_nonpos (by omega : P n-2*P i  ≤  0)]
      omega

lemma fold_neg {n : ℕ} (P : ℕ→ℤ) (valid : validFold n (fun k=> -P k)) : validFold n P := by
  obtain ⟨a,b,pa,ab,bn,ca,cb,g⟩ := valid
  refine ⟨a,b,pa,ab,bn,?_,?_,?_⟩
  · unfold admissibleCut at *; dsimp only at ca; omega
  · unfold admissibleCut at *; dsimp only at cb; omega
  · intro i hi
    have eq (k : ℕ) : foldedPrefix (fun j=> -P j) a b k= -foldedPrefix P a b k := by
      unfold foldedPrefix; ring
    have h := g i hi
    rw [eq,eq] at h
    dsimp only at h
    simpa only [show ∀x y:ℤ,-x-2*(-y)= -(x-2*y) from fun x y=>by ring,abs_neg] using h

theorem large_fold {n : ℕ} (P : ℕ→ℤ) (zero : P 0=0)
    (step : ∀ k, k < n → P (k+1)=P k+1 ∨ P k=P (k+1)+1) (high : 3  ≤  |P n|) : validFold n P := by
  rcases le_total (0:ℤ) (P n) with pos|neg
  · rw [abs_of_nonneg pos] at high
    exact large_pos_fold P zero step high
  · rw [abs_of_nonpos neg] at high
    apply fold_neg P
    exact large_pos_fold (fun k=> -P k) (by simp [zero]) (fun k hk=>by have := step k hk; omega) high

end HammingHighCutoff

namespace HammingHighCutoff
open Finset OMA.S_mo_491521 HammingIntervals HammingExchange

lemma altSign_flip (a b : Fin 2) : altSign a (b+1)= -altSign a b := by
  fin_cases a <;> fin_cases b <;> decide

theorem walk_mask {n : ℕ} (hp : 0 < n) (y : Word n) (a b k : ℕ) (ab : a ≤ b) (hk : k ≤ n) :
    walk hp (err (fun i=>y i+mask a b i)) k=foldedPrefix (walk hp (err y)) a b k := by
  rw [foldedPrefix,prefix_formula hp _ k hk,prefix_formula hp _ k hk,
    prefix_formula hp _ (min k b) (min_le_left _ _ |>.trans hk),
    prefix_formula hp _ (min k a) (min_le_left _ _ |>.trans hk),←sum_sub_distrib,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [←sign_increment,lt_min_iff]
  by_cases ik : i.val < k <;> by_cases ia : i.val < a <;> by_cases ib : i.val < b <;>
    simp [mask,ik,ia,ib,show a ≤ i.val ↔ ¬i.val < a by omega,altSign_flip] <;> omega

lemma walk_err_step {n : ℕ} (hp : 0 < n) (y : Word n) (k : ℕ) (hk : k < n) :
    walk hp (err y) (k+1)=walk hp (err y) k+increment (err y ⟨k,hk⟩) := by
  unfold walk
  rw [sum_range_succ]
  simp [Nat.mod_eq_of_lt hk]

theorem exchange_from_fold_all {m : ℕ} (hm : 2 ≤ m) (y : Word (m+1))
    (valid : validFold (m+1) (walk (by omega) (err y))) :
    ∃ S : Finset (Fin m), S.card=2 ∧ (∀ i∈S, y i.castSucc≠y i.succ) ∧
      ∀ d : ℕ, 2*d < m+1 → improves (m-2) d y S := by
  have hp : 0 < m+1 := by omega
  let P := walk hp (err y)
  change validFold (m+1) P at valid
  obtain ⟨a,b,apos,ab,bn,ca,cb,shrink⟩ := valid
  let i : Fin m := ⟨a-1,by omega⟩
  let j : Fin m := ⟨b-1,by omega⟩
  have left : i.val+1=a := by change a-1+1=a; omega
  have right : j.val+1=b := by change b-1+1=b; omega
  have cut (t : Fin m) (e : admissibleCut P (t.val+1)) : y t.castSucc≠y t.succ := by
    apply (edge_sign y t).mp
    have s1 := walk_err_step hp y t.val (by omega)
    have s2 := walk_err_step hp y (t.val+1) (by omega)
    change P (t.val+1)=P t.val+increment (err y t.castSucc) at s1
    change P (t.val+1+1)=P (t.val+1)+increment (err y t.succ) at s2
    unfold admissibleCut at e
    rw [Nat.add_sub_cancel] at e
    omega
  have ne : i≠j := by intro e; have q : i.val=j.val := congrArg Fin.val e; omega
  refine ⟨{i,j},by simp [ne],?_,?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|mem
    · exact cut i (left.symm ▸ ca)
    · rw [mem_singleton.mp mem]; exact cut j (right.symm ▸ cb)
  · intro d hd
    apply (improves_iff _ _ _ _ (mask a b) ?_).mpr
    · apply lower_volume_mono hm hd
      intro t
      let z : Word (m+1) := fun i=>y i+mask a b i
      change |corr (fun i=>z i+mask 0 t.val i)|  ≤  _
      have prefixCorr (w : Word (m+1)) : corr (fun i=>w i+mask 0 t.val i)=
          walk hp (err w) (m+1)-2*walk hp (err w) t.val := by
        rw [score_mask hp w (a:=0) (b:=t.val) (by omega) (by omega),score_end hp w,
          show walk hp (err w) 0=0 by simp [walk],sub_zero]
      rw [prefixCorr z,prefixCorr y]
      change |walk hp (err (fun i=>y i+mask a b i)) (m+1)-
        2*walk hp (err (fun i=>y i+mask a b i)) t.val| ≤ _
      rw [walk_mask hp y a b (m+1) ab.le le_rfl,walk_mask hp y a b t.val ab.le t.isLt.le]
      exact shrink t.val t.isLt.le
    · intro t
      rw [mask_edge ab,mem_insert,mem_singleton]
      simp only [Fin.ext_iff]
      omega

theorem exchange_from_fold {m d : ℕ} (hm : 2 ≤ m) (hd : 2*d < m+1) (y : Word (m+1))
    (valid : validFold (m+1) (walk (by omega) (err y))) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves (m-2) d y S := by
  obtain ⟨S,size,edges,all⟩ := exchange_from_fold_all hm y valid
  exact ⟨S,by omega,by omega,edges,all d hd⟩

theorem lower_exchange_large {m d : ℕ} (hm : 2 ≤ m) (hd : 2*d < m+1) (y : Word (m+1))
    (large : 3  ≤  |corr y|) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves (m-2) d y S := by
  apply exchange_from_fold hm hd y
  have hp : 0 < m+1 := by omega
  apply large_fold _ (by simp [walk]) (fun k hk=>walk_step hp (err y) k)
  rwa [←score_end hp y]

end HammingHighCutoff

namespace HammingHighCutoff
open Finset

def middleLevel (s P : ℕ→ℤ) (j : ℕ) := 2*P j+s j

private lemma seg_mono (f : ℕ→ℤ) {a b : ℕ} (ab : a ≤ b)
    (next : ∀ j, a ≤ j → j < b → f j ≤ f (j+1)) : f a ≤ f b := by
  induction b,ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (ih (fun j h l=>next j h (by omega))).trans (next b hb (by omega))

structure Turn (s : ℕ→ℤ) (m : ℕ) where
  p : ℕ
  q : ℕ
  pq : p < q
  qm : q < m
  first : s p=s (p+1)
  last : s q=s (q+1)
  opposite : s p≠s q
  gap : ∀ j, p < j → j < q → s j≠s (j+1)

/-- The next reversal of the orientation of persistent edges. -/
private lemma next_turn {m : ℕ} (s : ℕ→ℤ) {a b : ℕ} (ab : a < b) (bm : b < m)
    (ra : s a=s (a+1)) (rb : s b=s (b+1)) (op : s a≠s b) :
    ∃ t : Turn s m, a ≤ t.p ∧ s t.p=s a ∧
      ∀ j, a ≤ j → j < t.q → s j=s (j+1) → s j=s a := by
  classical
  let D := (Ioc a b).filter (fun j=>s j=s (j+1) ∧ s j≠s a)
  have db : b∈D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨ab,le_rfl⟩,rb,op.symm⟩
  let q := D.min' ⟨b,db⟩
  obtain ⟨qI,rq,sd⟩ := mem_filter.mp (show q∈D from D.min'_mem _)
  obtain ⟨aq,qb⟩ := mem_Ioc.mp qI
  have before (j : ℕ) (aj : a ≤ j) (jq : j < q) (e : s j=s (j+1)) : s j=s a := by
    by_contra n
    have lt : a < j := lt_of_le_of_ne aj (fun g=>n (congrArg s g.symm))
    have d : j∈D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,by omega⟩,e,n⟩
    have bound : q≤j := D.min'_le j d
    omega
  let E := (Ico a q).filter (fun j=>s j=s (j+1))
  have ea : a∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,aq⟩,ra⟩
  let p := E.max' ⟨a,ea⟩
  obtain ⟨ip,rp⟩ := mem_filter.mp (show p∈E from E.max'_mem _)
  obtain ⟨ap,pq⟩ := mem_Ico.mp ip
  have pd := before p ap pq rp
  refine ⟨⟨p,q,pq,by omega,rp,rq,fun e=>sd (e.symm.trans pd),?_⟩,ap,pd,before⟩
  intro j pj jq eq
  have e : j∈E := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,jq⟩,eq⟩
  have lim : j≤p := E.le_max' j e
  omega

private lemma middle_step {m : ℕ} (s P : ℕ→ℤ) (next : ∀ j, j ≤ m → P (j+1)=P j+s j)
    {j : ℕ} (jm : j < m) :
    middleLevel s P (j+1)=middleLevel s P j+s j+s (j+1) := by
  unfold middleLevel; rw [next j jm.le]; ring

private lemma middle_mono {m : ℕ} (s P : ℕ→ℤ) (bits : ∀j, j ≤ m → s j=1 ∨ s j= -1)
    (next : ∀j, j ≤ m → P (j+1)=P j+s j) {a b : ℕ} (ab : a ≤ b) (bm : b ≤ m)
    (dir : ℤ) (uniform : ∀j, a ≤ j → j < b → s j=s (j+1) → s j=dir) :
    (dir=1 → middleLevel s P a ≤ middleLevel s P b) ∧
    (dir= -1 → middleLevel s P b ≤ middleLevel s P a) := by
  have step (j : ℕ) (aj : a ≤ j) (jb : j < b) :
      (dir=1 → middleLevel s P j ≤ middleLevel s P (j+1)) ∧
      (dir= -1 → middleLevel s P (j+1) ≤ middleLevel s P j) := by
    have delta := middle_step s P next (by omega : j < m)
    have b1 := bits j (by omega)
    have b2 := bits (j+1) (by omega)
    by_cases eq : s j=s (j+1)
    · have := uniform j aj jb eq; omega
    · omega
  constructor
  · intro e; exact seg_mono _ ab (fun j aj jb=>(step j aj jb).1 e)
  · intro e
    have := seg_mono (fun j=> -middleLevel s P j) ab (fun j aj jb=>neg_le_neg ((step j aj jb).2 e))
    simpa only [neg_le_neg_iff] using this

private lemma turn_heights {m : ℕ} (s P : ℕ→ℤ) (bits : ∀j, j ≤ m → s j=1 ∨ s j= -1)
    (next : ∀j, j ≤ m → P (j+1)=P j+s j) (t : Turn s m) :
    P (t.q+1)=P (t.p+1) ∧
      ∀ k, t.p+1 ≤ k → k ≤ t.q+1 → P k=P (t.p+1) ∨ P k=P (t.p+1)+s t.p := by
  have pq := t.pq
  have qm := t.qm
  have flat (k : ℕ) (lo : t.p+1 ≤ k) (hi : k ≤ t.q) :
      middleLevel s P k = middleLevel s P (t.p+1) := by
    have ul (dir : ℤ) (j : ℕ) (aj : t.p+1 ≤ j) (jb : j < k) (e : s j=s (j+1)) : s j=dir :=
      False.elim (t.gap j (by omega) (by omega) e)
    have pos := (middle_mono s P bits next lo (by omega) 1 (ul 1)).1 rfl
    have neg := (middle_mono s P bits next lo (by omega) (-1) (ul (-1))).2 rfl
    omega
  have eq := flat t.q (by omega) le_rfl
  have sp := t.first
  have opp := t.opposite
  have bp := bits t.p (by omega)
  have bq := bits t.q (by omega)
  have nq := next t.q (by omega)
  unfold middleLevel at eq
  have ends : P (t.q+1)=P (t.p+1) := by omega
  refine ⟨ends,?_⟩
  intro k lo hi
  by_cases edge : k=t.q+1
  · left; simpa [edge] using ends
  · have f := flat k lo (by omega)
    have bk := bits k (by omega)
    unfold middleLevel at f
    omega

private lemma turn_fold {m : ℕ} (s P : ℕ→ℤ) (bits : ∀j, j ≤ m → s j=1 ∨ s j= -1)
    (next : ∀j, j ≤ m → P (j+1)=P j+s j) (t : Turn s m)
    (good : (s t.p=1 ∧ P (m+1) ≤ 2*P (t.p+1)) ∨
      (s t.p= -1 ∧ 2*P (t.p+1) ≤ P (m+1))) : validFold (m+1) P := by
  have pq := t.pq
  have qm := t.qm
  obtain ⟨equal,inside⟩ := turn_heights s P bits next t
  have ok (j : ℕ) (jm : j < m) (e : s j=s (j+1)) : admissibleCut P (j+1) := by
    have n1 := next j jm.le
    have n2 := next (j+1) (by omega)
    simp only [admissibleCut,Nat.add_sub_cancel]
    omega
  refine ⟨t.p+1,t.q+1,by omega,by omega,by omega,ok t.p (by omega) t.first,
    ok t.q qm t.last,?_⟩
  intro k hk
  unfold foldedPrefix
  rw [min_eq_right (by omega : t.q+1 ≤ m+1),min_eq_right (by omega : t.p+1 ≤ m+1),equal,
    sub_self,mul_zero,sub_zero]
  by_cases p : k ≤ t.p+1
  · rw [min_eq_left (by omega : k ≤ t.q+1),min_eq_left p,sub_self,mul_zero,sub_zero]
  · by_cases q : k ≤ t.q+1
    · rw [min_eq_left q,min_eq_right (by omega)]
      have est := inside k (by omega) q
      rcases le_total (0:ℤ) (P (m+1)-2*P k) with pos|neg
      · rw [abs_le,abs_of_nonneg pos]; omega
      · rw [abs_le,abs_of_nonpos neg]; omega
    · rw [min_eq_right (by omega : t.q+1 ≤ k),min_eq_right (by omega),equal,sub_self,mul_zero,sub_zero]

private lemma uniform_large {m : ℕ} (s P : ℕ→ℤ) (bits : ∀j, j ≤ m → s j=1 ∨ s j= -1)
    (zero : P 0=0) (next : ∀j, j ≤ m → P (j+1)=P j+s j)
    (many : 4 ≤ ((range m).filter (fun j=>s j=s (j+1))).card)
    (up : ∀ j, j < m → s j=s (j+1) → s j=1) : 3 ≤ P (m+1) := by
  have addUp (k : ℕ) (km : k ≤ m) : middleLevel s P k=middleLevel s P 0+
      2*(∑ j ∈ range k, if s j=s (j+1) then (1:ℤ) else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,middle_step s P next (by omega),ih (by omega)]
      have b1 := bits k (by omega)
      have b2 := bits (k+1) (by omega)
      by_cases same : s k=s (k+1)
      · rw [if_pos same]; have := up k (by omega) same; omega
      · rw [if_neg same]; omega
  have total := addUp m le_rfl
  rw [card_filter] at many
  zify at many
  have b0 := bits 0 (by omega)
  have bm := bits m le_rfl
  have fin := next m le_rfl
  unfold middleLevel at total
  rw [zero] at total
  omega

private lemma first_up_valid {m : ℕ} (s P : ℕ→ℤ) (bits : ∀j, j ≤ m → s j=1 ∨ s j= -1)
    (zero : P 0=0) (next : ∀j, j ≤ m → P (j+1)=P j+s j)
    (many : 4 ≤ ((range m).filter (fun j=>s j=s (j+1))).card)
    {a : ℕ} (_am : a < m) (ra : s a=s (a+1)) (up : s a=1)
    (init : ∀ j, j < a → s j≠s (j+1)) : validFold (m+1) P := by
  have endM : middleLevel s P m=2*P (m+1)-s m := by
    unfold middleLevel; rw [next m le_rfl]; ring
  have atCut (j : ℕ) (jm : j < m) : middleLevel s P j=2*P (j+1)-s j := by
    unfold middleLevel; rw [next j jm.le]; ring
  have atAfter (j : ℕ) (hit : s j=s (j+1)) :
      middleLevel s P (j+1)=2*P (j+1)+s j := by simp [middleLevel,hit]
  by_cases neg : ∃ b, b < m ∧ s b=s (b+1) ∧ s a≠s b
  · obtain ⟨b,bm,rb,opp⟩ := neg
    have ab : a < b := by
      by_contra! h
      rcases lt_or_eq_of_le h with small|eq
      · exact init b small rb
      · exact opp (congrArg s eq.symm)
    obtain ⟨t,ap,tp,before⟩ := next_turn s ab bm ra rb opp
    have pq := t.pq
    have qm := t.qm
    have tp1 : s t.p=1 := tp.trans up
    have tm : s t.q= -1 := by have := bits t.q (by omega); have := t.opposite; omega
    have lo : middleLevel s P 0 ≤ middleLevel s P t.p := by
      apply (middle_mono s P bits next (by omega) (by omega) 1 ?_).1 rfl
      intro j _ jp rep
      by_cases early : j<a
      · exact (init j early rep).elim
      · exact (before j (by omega) (by omega) rep).trans up
    rw [atCut t.p (by omega),tp1] at lo
    change 2*P 0+s 0 ≤ _ at lo
    rw [zero] at lo
    have b0 := bits 0 (by omega)
    have bm' := bits m le_rfl
    have eq := (turn_heights s P bits next t).1
    by_cases good : P (m+1) ≤ 2*P (t.p+1)
    · exact turn_fold s P bits next t (Or.inl ⟨tp1,good⟩)
    · have back : ∃ c, t.q < c ∧ c < m ∧ s c=s (c+1) ∧ s t.q≠s c := by
        by_contra! fail
        have limit : middleLevel s P m ≤ middleLevel s P (t.q+1) := by
          apply (middle_mono s P bits next (by omega) le_rfl (-1) ?_).2 rfl
          intro j qj jm rep
          have e := fail j (by omega) jm rep
          omega
        rw [atAfter t.q t.last,endM,tm,eq] at limit
        omega
      obtain ⟨c,qc,cm,rc,other⟩ := back
      obtain ⟨v,qv,vp,bef⟩ := next_turn s qc cm t.last rc other
      have vpq := v.pq
      have vqm := v.qm
      have vdir := vp.trans tm
      have lim : middleLevel s P v.p ≤ middleLevel s P t.q := by
        apply (middle_mono s P bits next qv (by omega) (-1) ?_).2 rfl
        intro j qj jp rep
        exact (bef j qj (by omega) rep).trans tm
      rw [atCut v.p (by omega),atCut t.q qm,vdir,tm,eq] at lim
      exact turn_fold s P bits next v (Or.inr ⟨vdir,by omega⟩)
  · have allUp (j : ℕ) (jm : j < m) (rep : s j=s (j+1)) : s j=1 := by
      by_contra! no
      exact neg ⟨j,jm,rep,by simpa [up,eq_comm] using no⟩
    apply large_pos_fold P zero
    · intro j jm
      have eq := next j (by omega)
      have := bits j (by omega)
      omega
    · exact uniform_large s P bits zero next many allUp

/-- Four persistent sign edges force a legitimate interval flip that contracts every rooted score. -/
theorem four_cuts_fold {m : ℕ} (s P : ℕ→ℤ) (bits : ∀j, j ≤ m → s j=1 ∨ s j= -1)
    (zero : P 0=0) (next : ∀j, j ≤ m → P (j+1)=P j+s j)
    (many : 4 ≤ ((range m).filter (fun j=>s j=s (j+1))).card) : validFold (m+1) P := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < ((range m).filter (fun j=>s j=s (j+1))).card)
  have ex : ∃ i, i < m ∧ s i=s (i+1) := ⟨i,mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  let a := Nat.find ex
  obtain ⟨am,rep⟩ := (show a < m ∧ s a=s (a+1) from Nat.find_spec ex)
  have init (j : ℕ) (ja : j<a) : s j≠s (j+1) := by
    intro eq; exact Nat.find_min ex ja ⟨by omega,eq⟩
  rcases bits a am.le with up|down
  · exact first_up_valid s P bits zero next many am rep up init
  · apply fold_neg P
    apply first_up_valid (fun k=> -s k) (fun k=> -P k) (a:=a)
    · intro j h; have := bits j h; omega
    · simp [zero]
    · intro j h; have := next j h; omega
    · simpa only [neg_inj] using many
    · exact am
    · exact congrArg Neg.neg rep
    · omega
    · intro j h; exact fun e=>init j h (neg_inj.mp e)

end HammingHighCutoff

namespace HammingHighCutoff
open Finset OMA.S_mo_491521 HammingExchange HammingIntervals

/-- The local exchange at cutoff two below the maximum holds for every eligible center and radius. -/
theorem second_high_cutoff_exchange_all {m : ℕ} (y : Word (m+1))
    (hy : 3 < jumps y) :
    ∃ S : Finset (Fin m), S.card=2 ∧ (∀ i∈S, y i.castSucc≠y i.succ) ∧
      ∀ d : ℕ, 2*d < m+1 → improves (m-2) d y S := by
  have cc : (changeEdges y).card=jumps y := change_count y
  have le : (changeEdges y).card ≤ m := by simpa using card_le_univ (changeEdges y)
  have hp : 0 < m+1 := by omega
  let s (k : ℕ) := increment (err y ⟨k%(m+1),Nat.mod_lt _ hp⟩)
  have val (i : Fin (m+1)) : s i.val=increment (err y i) := by
    simp [s,Nat.mod_eq_of_lt i.isLt]
  have eq (i : Fin m) : s i.val=s (i.val+1) ↔ y i.castSucc≠y i.succ := by
    change s i.castSucc.val=s i.succ.val ↔ _
    rw [val,val,edge_sign]
  have same : (changeEdges y).card=((range m).filter (fun j=>s j=s (j+1))).card := by
    apply card_nbij Fin.val
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(eq i).mpr (mem_filter.mp hi).2⟩
    · intro i _ j _ e; exact Fin.ext e
    · intro k hk
      obtain ⟨r,hit⟩ := mem_filter.mp hk
      let i : Fin m := ⟨k,mem_range.mp r⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(eq i).mp hit⟩,rfl⟩
  apply exchange_from_fold_all (by omega) y
  exact four_cuts_fold s (walk hp (err y))
    (fun j _=>by simp only [s,increment]; split <;> decide)
    (by simp [walk]) (fun j _=>sum_range_succ _ _) (by omega)

theorem second_high_cutoff_exchange {m d : ℕ} (hd : 2*d < m+1) (y : Word (m+1))
    (hy : 3 < jumps y) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves (m-2) d y S := by
  obtain ⟨S,size,edges,all⟩ := second_high_cutoff_exchange_all y hy
  exact ⟨S,by omega,by omega,edges,all d hd⟩

end HammingHighCutoff

#print axioms HammingHighCutoff.second_high_cutoff_exchange_all
#print axioms HammingHighCutoff.second_high_cutoff_exchange
