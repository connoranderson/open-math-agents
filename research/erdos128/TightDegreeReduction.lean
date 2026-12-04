import ChromaticReduction
import OMAReductions.R_Erdos128_erdos_128_R3_H2_R1
import OMAReductions.R_Erdos128_erdos_128_R1

/-!
# Sharp minimum degree in the residual case of Erdős 128

Every counterexample to R3 can be amplified until four disjoint independent
attachment sets are available. Each is taken from the neighbors of a vertex
inside a half of the blowup. Three sets provide the expansion margin for the
non-apex gadget vertices. Trimming the fourth makes the apex attain the least
integer degree permitted by the singleton expansion inequality.

Consequently the entire conjecture is equivalent to its higher-chromatic case
with this exact minimum degree, and to the registered low-degree leaf
R3.H2.R1.H2. The construction uses neither of the Vega classification proofs.
The density cutoff uses the merged R1 sparse-case bound by @ashnewmanjones.
-/

namespace Erdos128Chromatic
open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R3

/-- Every half of the blowup still exceeds the conjectured edge count by the
square of the blowup factor in the integer inequality. Its maximum internal
degree supplies a triangle-free neighborhood of the prescribed size. -/
theorem find_piece {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (bad : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      50*(G.induce S).edgeSet.ncard > (Fintype.card V)^2)
    (m q : ℕ) (hm : 1000*(Fintype.card V+1) ≤ 2*m)
    (hq : 25*q ≤ 2*((2*m)*Fintype.card V)+325)
    (R : Finset (V × Fin (2*m))) (hr : m*Fintype.card V ≤ #R) :
    ∃ A ⊆ R, #A=q ∧ (G.comap Prod.fst).IsIndepSet (↑A : Set (V × Fin (2*m))) := by
  classical
  let B : SimpleGraph (V × Fin (2*m)) := G.comap Prod.fst
  let n := Fintype.card V
  let t := 2*m
  obtain ⟨T,hTR,hT⟩ := Finset.exists_subset_card_eq hr
  obtain ⟨P,hP,hround⟩ := round_blowup G m (by omega) T hT
  have hb := bad P hP
  have gap := Nat.mul_le_mul_left (t^2) (show n^2+1 ≤ 50*(G.induce P).edgeSet.ncard from hb)
  change t^2*(G.induce P).edgeSet.ncard ≤ (B.induce (↑T : Set _)).edgeSet.ncard at hround
  have hex : ∃ v ∈ T, q ≤ #(T.filter (B.Adj v)) := by
    by_contra! hnone
    have hs := Finset.sum_le_sum (fun v hv => Nat.le_of_lt (hnone v hv))
    rw [Finset.sum_const,smul_eq_mul,← two_mul_induce_edgeSet_ncard,hT] at hs
    change 2*(B.induce (↑T : Set _)).edgeSet.ncard ≤ (m*n)*q at hs
    have hq' := Nat.mul_le_mul_left (m*n) hq
    change (m*n)*(25*q) ≤ (m*n)*(2*(t*n)+325) at hq'
    have hm' := Nat.mul_le_mul_right t hm
    change 1000*(n+1)*t ≤ t*t at hm'
    dsimp only [t] at *
    nlinarith only [hs,hq',hm',gap,hround,show 1 ≤ m by omega]
  obtain ⟨v,_,hv⟩ := hex
  obtain ⟨A,ha,hc⟩ := Finset.exists_subset_card_eq hv
  refine ⟨A,(ha.trans (Finset.filter_subset _ _)).trans hTR,hc,?_⟩
  intro x hx y hy _ hxy
  have hvx : G.Adj v.1 x.1 := (Finset.mem_filter.mp (ha hx)).2
  have hvy : G.Adj v.1 y.1 := (Finset.mem_filter.mp (ha hy)).2
  exact not_adj_of_cliqueFree_three htf hvx hxy hvy

/-- Repeatedly take an independent q-set outside the previous sets. -/
theorem four_pieces {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) (q : ℕ)
    (hfind : ∀ D : Finset W, #D ≤ 3*q →
      ∃ A ⊆ Dᶜ, #A=q ∧ B.IsIndepSet (↑A : Set W)) :
    ∃ L : Fin 4 → Finset W, (∀ i, #(L i)=q) ∧
      (∀ i, B.IsIndepSet (L i : Set W)) ∧ (∀ {i j w}, w ∈ L i → w ∈ L j → i=j) := by
  classical
  obtain ⟨A,_,ha,hia⟩ := hfind ∅ (by simp)
  obtain ⟨B₁,hbA,hb,hib⟩ := hfind A (by omega)
  have hAB := Finset.card_union_le A B₁
  obtain ⟨C,hcAB,hc,hic⟩ := hfind (A ∪ B₁) (by omega)
  have hABC := Finset.card_union_le (A ∪ B₁) C
  obtain ⟨D,hdABC,hd,hid⟩ := hfind (A ∪ B₁ ∪ C) (by omega)
  let L : Fin 4 → Finset W := ![A,B₁,C,D]
  refine ⟨L,?_,?_,?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i j w hi hj
    have nb (h : w ∈ B₁) : w ∉ A := Finset.mem_compl.mp (hbA h)
    have nc (h : w ∈ C) : w ∉ A ∧ w ∉ B₁ := by simpa using Finset.mem_compl.mp (hcAB h)
    have nd (h : w ∈ D) : w ∉ A ∧ w ∉ B₁ ∧ w ∉ C := by
      simpa using Finset.mem_compl.mp (hdABC h)
    fin_cases i <;> fin_cases j <;> simp_all [L]

/-- The apex has five shadow neighbors and the extra leaf. It is the sole
vertex with tag three, so its core neighborhood can be chosen independently. -/
theorem apex_degree {W : Type} [Fintype W] (B : SimpleGraph W) (L : Fin 4 → Finset W) :
    ((attachment B L).neighborSet (.inr 10)).ncard = #(L 3)+6 := by
  classical
  let K := Finset.univ.filter (gadget.Adj (10 : Fin 12))
  have hk : #K=6 := by
    change #(Finset.univ.filter (gadget.Adj (10 : Fin 12))) = 6
    decide +kernel
  have he : ((attachment B L).neighborSet (.inr 10)).toFinset = (L 3).disjSum K := by
    ext v
    cases v with
    | inl w =>
      rw [Finset.inl_mem_disjSum,Set.mem_toFinset]
      change w ∈ L (tag 10) ↔ w ∈ L 3
      rw [show tag 10 = 3 by decide]
    | inr j =>
      rw [Finset.inr_mem_disjSum,Set.mem_toFinset]
      change gadget.Adj 10 j ↔ j ∈ Finset.univ.filter (gadget.Adj 10)
      simp
  rw [Set.ncard_eq_toFinset_card',he,Finset.card_disjSum,hk]

theorem neighborhood_singleton {X : Type} (F : SimpleGraph X) (v : X) :
    neighborhood F {v} = F.neighborSet v := by
  ext w
  simp [neighborhood]

theorem sharp_expansion {W : Type} [Fintype W] (B : SimpleGraph W) (L : Fin 4 → Finset W)
    (hb : ∀ I : Finset W, I.Nonempty → B.IsIndepSet (I : Set W) →
      23*#I + 2*Fintype.card W + 301 ≤ 25*(neighborhood B I).ncard)
    (hl : ∀ i, i ≠ 3 → 2*Fintype.card W + 301 ≤ 25*#(L i))
    (hsharp : 23+2*Fintype.card (W ⊕ Fin 12) <
      25*((attachment B L).neighborSet (.inr 10)).ncard)
    (I : Finset (W ⊕ Fin 12)) (hne : I.Nonempty) (hi : (attachment B L).IsIndepSet (I : Set _)) :
    23*#I + 2*Fintype.card (W ⊕ Fin 12) < 25*(neighborhood (attachment B L) I).ncard := by
  classical
  let N := (neighborhood (attachment B L) I).toFinset
  have htotal := Finset.card_toLeft_add_card_toRight (u := I)
  have hsmall : #I.toRight ≤ 12 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [Fintype.card_sum,Fintype.card_fin,Set.ncard_eq_toFinset_card']
  change 23*#I+2*(Fintype.card W+12) < 25*#N
  by_cases hleft : I.toLeft.Nonempty
  · have hind : B.IsIndepSet (I.toLeft : Set W) := by
      intro x hx y hy hxy ha
      exact hi (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
        (fun h => hxy (Sum.inl.inj h)) (show (attachment B L).Adj (.inl x) (.inl y) from ha)
    have he := hb _ hleft hind
    have hsub : (neighborhood B I.toLeft).toFinset.map
        (Function.Embedding.inl : W ↪ W ⊕ Fin 12) ⊆ N := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨u,hu,ha⟩ := Set.mem_toFinset.mp hw
      exact Set.mem_toFinset.mpr ⟨.inl u,Finset.mem_toLeft.mp hu,ha⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map,← Set.ncard_eq_toFinset_card'] at hc
    omega
  · by_cases hother : ∃ j : Fin 12, j ≠ 10 ∧ Sum.inr j ∈ I
    · obtain ⟨j,hj,hjI⟩ := hother
      have tag_ne : ∀ v : Fin 12, v ≠ 10 → tag v ≠ 3 := by decide +kernel
      have hsub : (L (tag j)).map (Function.Embedding.inl : W ↪ W ⊕ Fin 12) ⊆ N := by
        intro z hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
        exact Set.mem_toFinset.mpr ⟨.inr j,hjI,hw⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map] at hc
      have hh := hl (tag j) (tag_ne j hj)
      have hz : #I.toLeft=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hleft]
      omega
    · have hall (z : W ⊕ Fin 12) (hz : z ∈ I) : z = Sum.inr 10 := by
        cases z with
        | inl w => exact (hleft ⟨w,Finset.mem_toLeft.mpr hz⟩).elim
        | inr j =>
          by_contra hn
          exact hother ⟨j,fun he => hn (congrArg Sum.inr he),hz⟩
      have he : I = {Sum.inr 10} := by
        obtain ⟨z,hz⟩ := hne
        apply Finset.Subset.antisymm
        · exact fun w hw => Finset.mem_singleton.mpr (hall w hw)
        · exact Finset.singleton_subset_iff.mpr (hall z hz ▸ hz)
      have hs := hsharp
      rw [Fintype.card_sum,Fintype.card_fin] at hs
      simpa only [N,he,Finset.card_singleton,mul_one,neighborhood_singleton,
        ← Set.ncard_eq_toFinset_card'] using hs

/-- The residual case. The displayed degree is the least integer allowed by
the R3 independent-set expansion inequality applied to a singleton. -/
def TightHigher : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → ¬G.Colorable 3 → 1000 ≤ Fintype.card V →
    2*(Fintype.card V)^2 < 25*G.edgeSet.ncard →
    (∃ v : V, (G.neighborSet v).ncard = (2*Fintype.card V+23)/25+1) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (↑I : Set V) →
      23*#I+2*Fintype.card V < 25*(neighborhood G I).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v)=v) ∧ ∀ v, G.Adj v (τ v)) →
    (∀ D : Finset V, 24*#D ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard ≤ (Fintype.card V)^2

theorem singleton_degree_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ∀ I : Finset V, I.Nonempty → G.IsIndepSet (↑I : Set V) →
      23*#I+2*Fintype.card V < 25*(neighborhood G I).ncard) (v : V) :
    (2*Fintype.card V+23)/25+1 ≤ (G.neighborSet v).ncard := by
  classical
  have hs : G.IsIndepSet (↑({v} : Finset V) : Set V) := by
    intro a ha b hb hab
    have ea := Finset.mem_singleton.mp ha
    have eb := Finset.mem_singleton.mp hb
    exact (hab (ea.trans eb.symm)).elim
  have hh := h {v} (Finset.singleton_nonempty _) hs
  rw [Finset.card_singleton,mul_one,neighborhood_singleton] at hh
  omega

set_option maxRecDepth 4000 in
theorem higher_of_tight (tight : TightHigher) : OMA.R_Erdos128_erdos_128_R3.H2 := by
  classical
  intro V _ G htf hfour _ hexp hmatch _
  by_contra! bad
  let n := Fintype.card V
  have hnpos : 1 ≤ n := by
    by_contra! hzero
    have hz : Fintype.card V = 0 := by change n=0; omega
    have h := bad (↑(∅ : Finset V) : Set V) (by rw [hz]; exact Nat.zero_le _)
    have he := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
    rw [Finset.sum_empty] at he
    omega
  let m := 1000*(n+1)
  let t := 2*m
  let W := V × Fin t
  let N := t*n
  let q := (2*N+325)/25
  let d := (2*(N+12)+23)/25+1
  let B : SimpleGraph W := G.comap Prod.fst
  have ht : 1000*(n+1) ≤ 2*m := by change m ≤ 2*m; omega
  have htlarge : 1000 ≤ t := by dsimp only [t,m]; omega
  have hN : 1000 ≤ N := htlarge.trans (by simpa [N] using Nat.mul_le_mul_left t hnpos)
  have hcW : Fintype.card W=N := by simp [W,N,n,Nat.mul_comm]
  have heq : N = 2*(m*n) := by dsimp only [N,t]; ring
  have hq : 25*q ≤ 2*N+325 := by dsimp only [q]; omega
  have hqbig : 2*N+301 ≤ 25*q := by dsimp only [q]; omega
  have hfind (D : Finset W) (hs : #D ≤ 3*q) :
      ∃ A ⊆ Dᶜ, #A=q ∧ B.IsIndepSet (↑A : Set W) := by
    apply find_piece G htf bad m q ht hq
    rw [Finset.card_compl,hcW]
    change m*n ≤ N-#D
    omega
  obtain ⟨P,hpc,hpi,hpd⟩ := four_pieces B q hfind
  have hsmall : d-6 ≤ #(P 3) := by rw [hpc]; dsimp only [d,q]; omega
  obtain ⟨A,hAP,ha⟩ := Finset.exists_subset_card_eq hsmall
  let L (i : Fin 4) := if i=3 then A else P i
  have hLP (i : Fin 4) : L i ⊆ P i := by
    by_cases hi : i=3
    · subst i
      simpa only [L,if_pos rfl] using hAP
    · simp only [L,if_neg hi]
      exact Finset.Subset.rfl
  let H := attachment B L
  have htotal : Fintype.card (W ⊕ Fin 12) = N+12 := by
    rw [Fintype.card_sum,hcW,Fintype.card_fin]
  have hdiv : 4 ∣ Fintype.card (W ⊕ Fin 12) := by
    obtain ⟨s,hs⟩ := hfour
    refine ⟨t*s+3,?_⟩
    rw [htotal]
    change t*Fintype.card V+12=_
    rw [hs]; ring
  have htri : H.CliqueFree 3 := attachment_triangle_free B L (core_triangle_free G htf t)
    (fun i _ ha _ hb hxy => hpi i (hLP i ha) (hLP i hb) hxy)
    (fun {i j w} hi hj => hpd (hLP i hi) (hLP j hj))
  have hdeg : (H.neighborSet (Sum.inr 10)).ncard=d := by
    rw [apex_degree]
    simp only [L,if_pos rfl,ha]
    dsimp only [d]; omega
  have hE (I : Finset (W ⊕ Fin 12)) (hne : I.Nonempty) (hi : H.IsIndepSet (↑I : Set _)) :
      23*#I+2*Fintype.card (W ⊕ Fin 12) < 25*(neighborhood H I).ncard := by
    apply sharp_expansion B L _ _ _ I hne hi
    · intro J hj hji
      exact (Nat.add_le_add_left (by omega : 301 ≤ t) _).trans (core_expansion G hexp t J hj hji)
    · intro i hi
      simpa [L,hi,hpc,hcW] using hqbig
    · change 23+2*Fintype.card (W ⊕ Fin 12) < 25*(H.neighborSet (Sum.inr 10)).ncard
      rw [hdeg,htotal]
      dsimp only [d]; omega
  obtain ⟨τ,hinv,hτ⟩ := hmatch
  let σ := τ.prodCongr (Equiv.refl (Fin t))
  have hM := attachment_matching B L σ (fun v => Prod.ext (hinv v.1) rfl)
    (fun v => hτ v.1)
  have hbad := bad_extension G m (by omega) ht bad H (fun _ _ h => h)
  have hdense : 2*(Fintype.card (W ⊕ Fin 12))^2 < 25*H.edgeSet.ncard := by
    by_contra! hs
    obtain ⟨S,hS,he⟩ := OMA.R_Erdos128_erdos_128_R1.sparse_case H hs
    exact (not_lt_of_ge he) (hbad S hS)
  obtain ⟨S,hs,he⟩ := tight _ H htri hdiv (attachment_not_three B L) (by omega) hdense
    ⟨.inr 10,by rw [hdeg,htotal]⟩ hE hM (robust_cycle_cover H hE)
  exact (not_lt_of_ge he) (hbad S hs)

theorem tight_iff_erdos128 : TightHigher ↔ type_of% @Erdos128.erdos_128 := by
  constructor
  · exact fun h => higher_iff_erdos128.mp (higher_of_tight h)
  · intro h V _ G htf _ _ _ _ _ _ _ _
    by_contra! bad
    exact h V G bad htf

/-- This is the actual low-minimum-degree leaf registered by the project. -/
theorem registered_low_iff_erdos128 :
    OMA.R_Erdos128_erdos_128_R3_H2_R1.H2 ↔ type_of% @Erdos128.erdos_128 := by
  constructor
  · intro low
    apply tight_iff_erdos128.mp
    intro V _ G htf h4 hc hn he hdeg hI hm hr
    obtain ⟨v,hv⟩ := hdeg
    exact low V G htf h4 hc ⟨v,by rw [hv]; omega⟩ he hI hm hr
  · intro h V _ G htf _ _ _ _ _ _ _
    by_contra! bad
    exact h V G bad htf

end Erdos128Chromatic
