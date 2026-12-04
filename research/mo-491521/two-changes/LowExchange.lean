import Geometry
import TwoChanges

/-! Improving moves at cutoff zero and the full cutoff. -/

namespace HammingLowCutoff
open Finset HammingExchange HammingIntervals OMA.S_mo_491521

lemma constant_of_zero {m : ℕ} (x : Word (m+1)) (hx : jumps x=0) :
    x=fun _=> x 0 := by
  have none : changeEdges x=∅ := card_eq_zero.mp ((change_count x).trans hx)
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have same : x i.castSucc=x i.succ := by
      by_contra ne
      have mem : i∈changeEdges x := mem_filter.mpr ⟨mem_univ _,ne⟩
      rw [none] at mem
      exact notMem_empty _ mem
    exact same.symm.trans ih

/-- A nonconstant binary word contains a nonempty run opposite any prescribed bit.
Flipping that run removes one or two changes and only corrects disagreements. -/
theorem erase_run {m : ℕ} (y : Word (m+1)) (s : Fin 2) (hy : 0 < jumps y) :
    ∃ t : Word (m+1), 0  <  (changeEdges t).card ∧ (changeEdges t).card  ≤  2 ∧
      (∀ i∈changeEdges t, y i.castSucc≠y i.succ) ∧
      (∀ i, t i ≠ 0 → y i ≠ s) := by
  classical
  have values (q : Fin 2) : ∃ i, y i≠q := by
    by_contra! all
    have eq : y=fun _=>q := funext all
    rw [eq,jumps_constant] at hy
    omega
  obtain ⟨u,hu⟩ := values s
  let bit (j : ℕ) := if hj : j  <  m + 1 then y ⟨j,hj⟩ else s
  have ex : ∃ j, bit j≠s := ⟨u.val,by simpa only [bit,dif_pos u.isLt] using hu⟩
  let a := Nat.find ex
  have badA : bit a ≠ s := Nat.find_spec ex
  have am : a  <  m + 1 := by by_contra! no; simp only [bit,dif_neg (by omega : ¬ a < m+1),ne_eq,not_true_eq_false] at badA
  have exB : ∃ j, a < j ∧ bit j=s := ⟨m+1,am,by simp [bit]⟩
  let b := Nat.find exB
  obtain ⟨ab,goodB⟩ : a < b ∧ bit b=s := Nat.find_spec exB
  have after (j : ℕ) (haj : a ≤ j) (hjb : j < b) : bit j≠s := by
    by_cases eq : j=a
    · simpa [eq] using badA
    · intro good
      have := Nat.find_min' exB (show a < j ∧ bit j=s from ⟨by omega,good⟩)
      change b ≤ j at this
      omega
  have before (j : ℕ) (hja : j < a) : bit j=s := by
    by_contra no
    have := Nat.find_min' ex no
    change a ≤ j at this
    omega
  let t : Word (m+1) := fun i=> if a ≤ i.val ∧ i.val < b then 1 else 0
  have edges (i : Fin m) : i∈changeEdges t ↔ i.val+1=a ∨ i.val+1=b := by
    simp only [changeEdges,mem_filter,mem_univ,true_and,t,Fin.val_castSucc,Fin.val_succ]
    split_ifs  <;> omega
  have only (i : Fin (m+1)) (hi : t i≠0) : y i≠s := by
    have inside : a ≤ i.val ∧ i.val < b := by by_contra h; simp [t,h] at hi
    simpa only [bit,dif_pos i.isLt] using after i.val inside.1 inside.2
  refine ⟨t,?_,?_,?_,only⟩
  · by_contra! none
    have jz : jumps t=0 := by rw [←change_count]; omega
    have uniform := constant_of_zero t jz
    let v : Fin (m+1) := ⟨a,am⟩
    have good : t v=1 := by simp [v,t,ab]
    have all (i : Fin (m+1)) : t i=1 := (congrFun uniform i).trans ((congrFun uniform v).symm.trans good)
    obtain ⟨i,hi⟩ := values (s+1)
    have neq := only i (by rw [all]; decide)
    omega
  · have bound : (changeEdges t).card  ≤  ({a,b} : Finset ℕ).card := by
      apply card_le_card_of_injOn (fun i : Fin m=>i.val+1)
      · intro e he
        simpa using (edges e).mp he
      · intro e _ f _ eq
        apply Fin.ext; exact Nat.add_right_cancel eq
    simpa [ab.ne] using bound
  · intro i hi
    have hm : i.val+1  <  m + 1 := by omega
    have lhs : bit i.val=y i.castSucc := by simp only [bit,dif_pos (by omega : i.val < m+1)]; rfl
    have rhs : bit (i.val+1)=y i.succ := by simp only [bit,dif_pos hm]; rfl
    rw [←lhs,←rhs]
    rcases (edges i).mp hi with first|last
    · have old := before i.val (by omega)
      rw [old,first]; exact badA.symm
    · have old := after i.val (by omega) (by omega)
      simpa [last,goodB] using old

lemma zero_unique {m d : ℕ} (hd : 2*d  <  m+1) (y : Word (m+1)) :
    volume (m+1) 0 d y  ≤  1 := by
  unfold volume
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨_,hxj,hxd⟩ := mem_filter.mp hx
  obtain ⟨_,hzj,hzd⟩ := mem_filter.mp hz
  have cx := constant_of_zero x (by omega)
  have cz := constant_of_zero z (by omega)
  by_contra diff
  have distinct : x 0 ≠ z 0 := by
    intro eq
    exact diff (cx.trans ((congrArg (fun s : Fin 2=>fun _ : Fin (m+1)=>s) eq).trans cz.symm))
  have antipode : flipped x=z := by
    funext i
    change x i+1=z i
    have atx := congrFun cx i
    have atz := congrFun cz i
    change x i=x 0 at atx
    change z i=z 0 at atz
    omega
  have sum := antipodal_length x y
  rw [antipode] at sum
  omega

/-- At cutoff zero every nonconstant center permits removal of one monochromatic run. -/
theorem zero_exchange {m d : ℕ} (hd : 2*d  <  m+1) (y : Word (m+1)) (hy : 0 < jumps y) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves 0 d y S := by
  classical
  by_cases zero : volume (m+1) 0 d y=0
  · obtain ⟨t,pos,small,edges,_⟩ := erase_run y 0 hy
    refine ⟨changeEdges t,pos,small,edges,(improves_iff 0 d y _ t ?_).mpr (by rw [zero]; omega)⟩
    intro i; simp [changeEdges]
  have nonempty : (univ.filter (fun x : Word (m+1)=>jumps x ≤ 0 ∧ hammingDist x y ≤ d)).Nonempty :=
    card_pos.mp (show 0 < volume (m+1) 0 d y by omega)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨_,jx,dx⟩ := mem_filter.mp hx
  have cx := constant_of_zero x (by omega)
  obtain ⟨t,pos,small,edges,bad⟩ := erase_run y (x 0) hy
  refine ⟨changeEdges t,pos,small,edges,(improves_iff 0 d y _ t (by intro i; simp [changeEdges])).mpr ?_⟩
  have closer : hammingDist x (fun i=>y i+t i)  ≤  hammingDist x y := by
    apply card_le_card
    intro i hi
    have ne := (mem_filter.mp hi).2
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro same
    have atx := congrFun cx i
    change x i = x 0 at atx
    have keep : t i=0 := by
      by_contra h
      exact bad i h (same.symm.trans atx)
    exact ne (by simpa [keep] using same)
  have newnear : 0  <  volume (m+1) 0 d (fun i=>y i+t i) :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,jx,closer.trans dx⟩⟩
  have := zero_unique hd y
  omega

/-- At the maximal cutoff translation preserves the entire ball cardinality. -/
theorem maximal_exchange {m d : ℕ} (y : Word (m+1)) (hy : 0 < jumps y) :
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i∈S, y i.castSucc≠y i.succ) ∧ improves m d y S := by
  have bound (x : Word (m+1)) : jumps x ≤ m := by
    rw [←change_count]
    simpa using card_le_univ (changeEdges x)
  have nonempty := card_pos.mp ((change_count y).symm ▸ hy)
  obtain ⟨i,edge⟩ := nonempty
  let S : Finset (Fin m) := {i}
  obtain ⟨t,ht⟩ := OMA.R_mo_491521_R2.realize_edges S
  refine ⟨S,by simp [S],by simp [S],?_,(improves_iff m d y S t ht).mpr ?_⟩
  · intro j hj
    have eq : j=i := mem_singleton.mp hj
    exact eq ▸ (mem_filter.mp edge).2
  · let F : Word (m+1) ≃ Word (m+1) := ⟨fun x i=>x i+t i,fun x i=>x i-t i,
      fun x=>by funext i; simp,fun x=>by funext i; simp⟩
    apply le_of_eq
    apply card_equiv F
    intro x
    have dd : hammingDist (F x) (F y)=hammingDist x y :=
      hammingDist_comp (fun i v=>v+t i) (fun _ _ _ h=>add_right_cancel h)
    change (x ∈ univ.filter _) ↔ F x ∈ univ.filter (fun w=>jumps w ≤ m ∧ hammingDist w (F y) ≤ d)
    simp only [mem_filter,mem_univ,true_and,bound,dd]

end HammingLowCutoff

#print axioms HammingLowCutoff.zero_exchange
#print axioms HammingLowCutoff.maximal_exchange
