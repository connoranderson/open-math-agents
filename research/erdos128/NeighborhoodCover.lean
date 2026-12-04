import PairDeletion
import VegaExclusion
import VegaClassification
import OMAReductions.R_Erdos128_erdos_128_R2_H2_R3

/-!
# Sparse halves and neighborhood inclusion

The high-minimum-degree bound is a consequence of the project's R2 lemmas
and the merged Vega classification and exclusion by @iskamag. Pulling a graph
back along a choice of dominating vertices extends that bound even when many
of the original vertices have degree at most n/3.
-/

namespace Erdos128PairDeletion
open SimpleGraph

theorem sparse_mono {V : Type} [Fintype V] {G M : SimpleGraph V} (hGM : G ≤ M)
    (hs : Sparse M) : Sparse G := by
  obtain ⟨S,hS,he⟩ := hs
  have hsub : G.induce S ≤ M.induce S := fun _ _ h => hGM h
  have hc := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hsub) (Set.toFinite _)
  exact ⟨S,hS,(Nat.mul_le_mul_left 50 hc).trans he⟩

theorem third_of_vega (exclude : OMA.R_Erdos128_erdos_128_R2_H2_R3.H1)
    (classify : OMA.R_Erdos128_erdos_128_R2_H2_R3.H2)
    {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (hd : ∀ v : V, Fintype.card V < 3*(G.neighborSet v).ncard) : Sparse G := by
  classical
  by_contra bad
  obtain ⟨M,hm,ht,hmax⟩ := OMA.R_Erdos128_erdos_128_R2.exists_maximal_triangleFree G htf
  have hbad : ¬Sparse M := fun h => bad (sparse_mono hm h)
  unfold Sparse at hbad
  push Not at hbad
  have hdeg (v : V) : Fintype.card V < 3*(M.neighborSet v).ncard := by
    have sub : G.neighborSet v ⊆ M.neighborSet v := fun _ h => hm h
    exact (hd v).trans_le (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard sub (Set.toFinite _)))
  have hα := OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card M ht hbad
  have hχ := OMA.R_Erdos128_erdos_128_R2.not_colorable_three_of_gt_third M ht hbad hdeg
  have hn := OMA.R_Erdos128_erdos_128_R2.six_le_card M ht hbad
  exact exclude V M (by omega) ht hα hdeg hbad (classify V M ht hmax hdeg hχ)

/-- Simultaneously send each vertex to one with a larger neighborhood.
The resulting graph on the original vertices contains every original edge.
Every chosen image's original neighbors remain neighbors of its preimages. -/
theorem neighborhood_completion {V : Type} (G : SimpleGraph V) (f : V → V)
    (h : ∀ v, G.neighborSet v ⊆ G.neighborSet (f v)) :
    G ≤ G.comap f ∧ ∀ v, G.neighborSet (f v) ⊆ (G.comap f).neighborSet v := by
  have hstar (v : V) : G.neighborSet (f v) ⊆ (G.comap f).neighborSet v := by
    intro w hw
    exact (show G.Adj (f w) (f v) from h w (show G.Adj w (f v) from (show G.Adj (f v) w from hw).symm)).symm
  exact ⟨fun u _ hu => hstar u (h u hu),hstar⟩

/-- Among all neighborhoods containing that of v, choose one of maximum size. -/
theorem maximal_neighborhood_above {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ u, G.neighborSet v ⊆ G.neighborSet u ∧
      ∀ w, G.neighborSet u ⊆ G.neighborSet w → G.neighborSet u = G.neighborSet w := by
  classical
  let C := Finset.univ.filter (fun u => G.neighborSet v ⊆ G.neighborSet u)
  have hv : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.Subset.rfl⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image C (fun x => (G.neighborSet x).ncard) ⟨v,hv⟩
  have hsub := (Finset.mem_filter.mp hu).2
  refine ⟨u,hsub,?_⟩
  intro w hw
  have hwc : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub.trans hw⟩
  exact Set.eq_of_subset_of_ncard_le hw (hmax w hwc) (Set.toFinite _)


/-- For the high-degree argument, a low-degree vertex may be replaced by any
vertex with a containing neighborhood. All such choices may be made together. -/
private theorem cover_of_third
    (third : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.CliqueFree 3 →
      (∀ v, Fintype.card W < 3*(H.neighborSet v).ncard) → Sparse H)
    {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (cover : ∀ v : V, ∃ w, G.neighborSet v ⊆ G.neighborSet w ∧
      Fintype.card V < 3*(G.neighborSet w).ncard) : Sparse G := by
  classical
  choose f hf hd using cover
  obtain ⟨hle,hstar⟩ := neighborhood_completion G f hf
  apply sparse_mono hle
  apply third V (G.comap f)
  · intro S hs
    obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := Finset.card_eq_three.mp hs.2
    exact OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three htf
      (show G.Adj (f p) (f q) from hs.1 (by simp) (by simp) hpq)
      (show G.Adj (f q) (f r) from hs.1 (by simp) (by simp) hqr)
      (show G.Adj (f p) (f r) from hs.1 (by simp) (by simp) hpr)
  · intro v
    exact (hd v).trans_le (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard (hstar v) (Set.toFinite _)))

/-- A counterexample must have an inclusion-maximal open neighborhood which
still has size at most n/3. -/
private theorem maximal_low_of_cover
    (covered : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.CliqueFree 3 →
      (∀ v : W, ∃ w, H.neighborSet v ⊆ H.neighborSet w ∧
        Fintype.card W < 3*(H.neighborSet w).ncard) → Sparse H)
    {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3) (bad : ¬Sparse G) :
    ∃ u : V, 3*(G.neighborSet u).ncard ≤ Fintype.card V ∧
      ∀ w, G.neighborSet u ⊆ G.neighborSet w → G.neighborSet u = G.neighborSet w := by
  classical
  by_contra! hu
  apply bad (covered V G htf _)
  intro v
  obtain ⟨w,hw,hmax⟩ := maximal_neighborhood_above G v
  refine ⟨w,hw,?_⟩
  by_contra! h
  obtain ⟨z,hz,hne⟩ := hu w h
  exact hne (hmax z hz)


/-- Every finite triangle-free graph with minimum degree greater than n/3 has
a sparse half. The two Vega inputs are the previously merged proofs. -/
theorem sparse_of_third {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (hd : ∀ v : V, Fintype.card V < 3*(G.neighborSet v).ncard) : Sparse G :=
  third_of_vega AcceptedVegaExclusion.OMA.solution AcceptedVegaClassification.OMA.solution G htf hd

theorem sparse_of_neighborhood_cover {V : Type} [Fintype V] (G : SimpleGraph V)
    (htf : G.CliqueFree 3) (cover : ∀ v : V, ∃ w, G.neighborSet v ⊆ G.neighborSet w ∧
      Fintype.card V < 3*(G.neighborSet w).ncard) : Sparse G :=
  cover_of_third (fun _ _ => sparse_of_third) G htf cover

theorem maximal_low {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (bad : ¬Sparse G) :
    ∃ u : V, 3*(G.neighborSet u).ncard ≤ Fintype.card V ∧
      ∀ w, G.neighborSet u ⊆ G.neighborSet w → G.neighborSet u = G.neighborSet w :=
  maximal_low_of_cover (fun _ _ => sparse_of_neighborhood_cover) G htf bad

/-- The sharp dominated vertex of R3 cannot be the only vertex of degree at
most n/3. Another such vertex has an inclusion-maximal open neighborhood. -/
theorem second_low {V : Type} [Fintype V] (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (bad : ¬Sparse G) {a b : V} (dom : G.neighborSet a ⊆ G.neighborSet b)
    (strict : (G.neighborSet a).ncard < (G.neighborSet b).ncard) :
    ∃ u : V, u ≠ a ∧ 3*(G.neighborSet u).ncard ≤ Fintype.card V ∧
      ∀ w, G.neighborSet u ⊆ G.neighborSet w → G.neighborSet u = G.neighborSet w := by
  obtain ⟨u,hu,hm⟩ := maximal_low G htf bad
  refine ⟨u,?_,hu,hm⟩
  rintro rfl
  rw [hm b dom] at strict
  exact Nat.lt_irrefl _ strict

/-- A single puncture that can be completed to high minimum degree by
neighborhood inclusion suffices. No condition is imposed on the number of
low-degree vertices of the original graph. -/
theorem sparse_of_punctured_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htf : G.CliqueFree 3) {a c : V} (hac : G.Adj a c) (hn : 100 ∣ Fintype.card V)
    (hd : (G.neighborSet a).ncard ≤ sharpDegree (Fintype.card V))
    (cover : let R := (remainder a c : Set V)
             let H := G.induce R
             ∀ v : R, ∃ w : R, H.neighborSet v ⊆ H.neighborSet w ∧
               Fintype.card R < 3*(H.neighborSet w).ncard) : Sparse G := by
  apply sharp_hundred_lift G hac hn hd
  apply sparse_of_neighborhood_cover _ ((G.cliqueFree_induce_iff _ _).mpr htf.cliqueFreeOn)
  exact cover

end Erdos128PairDeletion
