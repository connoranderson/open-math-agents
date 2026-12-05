import Erdos827Bound.Rainbow61

open Finset LinkWedges
namespace Erdos827Bound
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private def squareCap (n : ℕ) : ℕ := 3364*(n/58) + (n%58)^2

private theorem squareCap_add (x y : ℕ) : squareCap x + squareCap y ≤ squareCap (x+y) := by
  unfold squareCap
  have hx := Nat.mod_lt x (by decide : 0<58)
  have hy := Nat.mod_lt y (by decide : 0<58)
  by_cases hc : x%58+y%58<58
  · have hm : (x+y)%58=x%58+y%58 := by omega
    have hd : (x+y)/58=x/58+y/58 := by omega
    rw [hm,hd]
    ring_nf
    omega
  · have hm : (x+y)%58+58=x%58+y%58 := by omega
    have hd : (x+y)/58=x/58+y/58+1 := by omega
    rw [hd]
    have aux (u v w : ℤ) (hu : u≤58) (hv : v≤58) (hw : w+58=u+v) :
        u^2+v^2 ≤ 3364+w^2 := by
      have hw' : w=u+v-58 := by omega
      rw [hw']
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    have tt : (x%58)^2 + (y%58)^2 ≤ 3364+((x+y)%58)^2 := by
      exact_mod_cast aux (x%58) (y%58) ((x+y)%58) (by omega) (by omega) (by exact_mod_cast hm)
    omega

private theorem squareCap_small {x : ℕ} (hx : x ≤ 58) : x^2 ≤ squareCap x := by
  rcases hx.eq_or_lt with rfl|h
  · decide
  · simp [squareCap,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

private theorem squareCap_sum {ι : Type*} (s : Finset ι) (m : ι → ℕ) (hm : ∀i∈s,m i ≤ 58) :
    (∑i∈s,(m i)^2) ≤ squareCap (∑i∈s,m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [squareCap]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Nat.add_le_add (squareCap_small (hm i (mem_insert_self ..)))
      (ih (fun j hj => hm j (mem_insert_of_mem hj)))).trans (squareCap_add ..)

private theorem choose_square (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

/-- A color on 58 link vertices has at most 58 edges. Among 1653 total edges the
maximum pair count is attained by 28 classes of size 58 and one class of size 29. -/
theorem tight_apex {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i∈s,m i≤58) (he : ∑ i∈s,m i=1653) : (∑ i∈s,(m i).choose 2) ≤ 46690 := by
  have h := squareCap_sum s m hm
  have eq : (∑ i∈s,(m i)^2) = 2*(∑ i∈s,(m i).choose 2) + ∑ i∈s,m i := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (choose_square _).symm)
  rw [eq,he] at h
  change 2*(∑i∈s,(m i).choose 2)+1653 ≤ 95033 at h
  omega

private def through (c : Finset α → κ) (X : Finset α) (a : α) (k : κ) :=
  (X.powersetCard 3).filter fun T => a∈T ∧ c T=k

private theorem sum_through (c : Finset α → κ) (X : Finset α) {a : α} (ha : a∈X) :
    (∑ k∈(X.powersetCard 3).image c,#(through c X a k)) = (#X-1).choose 2 := by
  classical
  let G := (X.powersetCard 3).filter (a∈·)
  have h (k : κ) : through c X a k = G.filter (fun T => c T=k) := by
    ext T
    simp [through,G,and_assoc]
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  have i : G.filter (fun T => c T ∈ (X.powersetCard 3).image c) = G := by
    apply filter_true_of_mem
    intro T hT
    exact mem_image_of_mem _ (mem_filter.mp hT).1
  have id : G = (X.powersetCard 3).filter ({a} ⊆ ·) := by ext T; simp [G]
  rw [i,id,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),card_singleton]

private noncomputable def atApex (c : Finset α → κ) (X : Finset α) (a : α) := by
  classical
  exact (samePairs c X 4 ∪ samePairs c X 5).filter (fun p => ∀ T∈p,a∈T)

private theorem atApex_bound {c : Finset α → κ} {X : Finset α} (cap : PairCap c X)
    (hn : #X=59) {a : α} (ha : a∈X) : #(atApex c X a) ≤ 46690 := by
  classical
  let K := (X.powersetCard 3).image c
  let F (k : κ) := (through c X a k).powersetCard 2
  have incl : atApex c X a ⊆ K.biUnion F := by
    intro p hp
    obtain ⟨hP,hA⟩ := mem_filter.mp hp
    obtain ⟨k,hk⟩ : ∃ k, p∈samePairs c X k := by
      rcases mem_union.mp hP with h|h
      · exact ⟨4,h⟩
      · exact ⟨5,h⟩
    obtain ⟨ht,h2,hm,_⟩ := mem_samePairs.mp hk
    obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < #p)
    exact mem_biUnion.mpr ⟨c T,mem_image_of_mem _ (mem_powersetCard.mpr (ht T hT)),
      mem_powersetCard.mpr ⟨fun U hU => mem_filter.mpr ⟨mem_powersetCard.mpr (ht U hU),
        hA U hU,hm U hU T hT⟩,h2⟩⟩
  have halt := (card_le_card incl).trans card_biUnion_le
  simp only [F,card_powersetCard] at halt
  refine halt.trans (tight_apex _ _ ?_ ?_)
  · intro k _
    have h := fan_count_le cap ha k
    change #(through c X a k) ≤ #X-1 at h
    omega
  · have h := sum_through c X ha
    change (∑ k∈(X.powersetCard 3).image c,#(through c X a k)) = 1653
    rw [h,hn]
    decide

/-- Count each chord-sharing collision twice and each singleton-sharing collision once,
using its common points as apices. -/
theorem fan_identity (c : Finset α → κ) (X : Finset α) :
    (∑ a∈X,#(atApex c X a)) = 2*#(samePairs c X 4) + #(samePairs c X 5) := by
  classical
  let F := samePairs c X 4 ∪ samePairs c X 5
  let haveA (p : Finset (Finset α)) (a : α) := ∀ T∈p,a∈T
  have sumrev : (∑ a∈X,#(atApex c X a)) = ∑ p∈F,#(X.filter (haveA p)) := by
    change (∑ a∈X,#(F.filter (fun p => haveA p a))) = _
    simp_rw [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have apcount {k} {p} (hp : p∈samePairs c X k) : #(X.filter (haveA p)) = 6-k := by
    obtain ⟨ht,h2,_,hs⟩ := mem_samePairs.mp hp
    obtain ⟨T,U,ne,rfl⟩ := card_eq_two.mp h2
    have hT := ht T (by simp)
    have hU := ht U (by simp)
    have e : X.filter (haveA {T,U}) = T∩U := by
      ext a
      change (a ∈ X.filter (fun z => ∀ V∈({T,U} : Finset (Finset α)),z∈V)) ↔ _
      constructor
      · intro h
        exact mem_inter.mpr ⟨(mem_filter.mp h).2 T (by simp),(mem_filter.mp h).2 U (by simp)⟩
      · intro h
        obtain ⟨hat,hau⟩ := mem_inter.mp h
        refine mem_filter.mpr ⟨hT.1 hat,?_⟩
        intro V hv
        rcases mem_insert.mp hv with rfl|hv
        · exact hat
        · exact (mem_singleton.mp hv) ▸ hau
    have h := card_union_add_card_inter T U
    have hu : #(T∪U)=k := by simpa [support] using hs
    rw [e]
    omega
  have dis : Disjoint (samePairs c X 4) (samePairs c X 5) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h := (mem_samePairs.mp hp).2.2.2
    have h' := (mem_samePairs.mp hq).2.2.2
    omega
  rw [sumrev,sum_union dis,sum_const_nat (m:=2) (fun p hp => apcount hp),
    sum_const_nat (m:=1) (fun p hp => apcount hp)]
  omega

theorem fan_sharp59 {c : Finset α → κ} {X : Finset α} (cap : PairCap c X) (hn : #X=59) :
    2*#(samePairs c X 4)+#(samePairs c X 5) ≤ 2754710 := by
  rw [← fan_identity]
  calc _ ≤ ∑ a∈X,46690 := sum_le_sum fun a ha => atApex_bound cap hn ha
       _ = _ := by simp [hn]

theorem edge_sharp59 {c : Finset α → κ} {X : Finset α} (cap : PairCap c X) (hn : #X=59) :
    #(samePairs c X 4) ≤ 47908 := by
  have h := edge_parity cap
  rw [card_powersetCard,hn] at h
  exact h

end Erdos827Bound
