import Mathlib

/-!
# Sharp finite integer models for ordered midpoint systems

Every strictly increasing list of n ≥ 2 real numbers admits an increasing
integer model in [0, 2^(n-2)] preserving every equality of pair sums.
The bound is optimal even if one requires only midpoint preservation.

The construction keeps the original homogeneous equations and requires
adjacent gaps of at least one. It selects a vertex where the equations and
tight gap inequalities have full rank. Multiplication by the absolute
determinant gives integral coordinates. In each cofactor every midpoint
or pair-sum row is a sum of two directed incidence rows. The incidence minors
are totally unimodular, giving the bound 2^r when r double rows survive.
If q gap equations are tight in the selected basis, Cramer's numerators
are bounded by q·2^(n-1-q) ≤ 2^(n-2).

For sharpness the points 0,1,2,4,... force successive distances to double.
The final result gives an exact finite test for the smallest independence
number of a three-progression hypergraph on n ordered points. This concerns
local support cuts in the Erdős 142 finite problem. Its asymptotic is open.

The transfer-row determinant comparison appears in Henry Shin, Lemma 7.1
(arXiv:2609.01690), and Enkai Zhang, Lemma 2.4 (arXiv:2609.08915). The
ordered-cone argument in Zhang also gives the one-way upper bound by summing
independent original rays. The powers-of-two obstruction was described by
Vsevolod Lev (MathOverflow answer 225776). This file gives a direct formal
proof by selecting tight affine gap rows.

The unrestricted-subset function is studied by H. L. Abbott, A. C. Liu,
and J. Riddell, J. Austral. Math. Soc. 18 (1974), 188–193,
doi:10.1017/S144678870001990X.
-/

/- Bounds on minors of matrices whose rows are sums of oriented incidence rows. -/

namespace Rank142

/-- The oriented incidence of u and v at the retained column x. -/
def incidence {V : Type*} [DecidableEq V] (u v x : V) : ℤ :=
  (if x = u then 1 else 0) - (if x = v then 1 else 0)

theorem abs_incidence_le_one {V : Type*} [DecidableEq V] (u v x : V) :
    |incidence u v x| ≤ 1 := by
  unfold incidence
  split <;> split <;> decide

private theorem incidence_row_cases {V J : Type*} [DecidableEq V] [Fintype J]
    (col : J → V) (hc : Function.Injective col) (u v : V) :
    (∑ j, incidence u v (col j)) = 0 ∨
    ∃ j, ∀ k, k ≠ j → incidence u v (col k) = 0 := by
  classical
  by_cases ha : ∃ a, col a = u
  · obtain ⟨a, rfl⟩ := ha
    by_cases hb : ∃ b, col b = v
    · obtain ⟨b, rfl⟩ := hb
      left
      simp [incidence, Finset.sum_sub_distrib, hc.eq_iff]
    · right
      push Not at hb
      exact ⟨a, fun k hk => by simp [incidence, hc.eq_iff, hk, hb k]⟩
  · push Not at ha
    by_cases hb : ∃ b, col b = v
    · obtain ⟨b, rfl⟩ := hb
      right
      exact ⟨b, fun k hk => by simp [incidence, hc.eq_iff, hk, ha k]⟩
    · push Not at hb
      left
      simp [incidence, ha, hb]

/-- Restricting an oriented incidence matrix to any square collection of rows
and distinct columns gives determinant in {-1,0,1}. An endpoint may be absent. -/
theorem det_incidence {V : Type*} [DecidableEq V] {m : ℕ}
    (u v : Fin m → V) (col : Fin m → V) (hc : Function.Injective col)
    (M : Matrix (Fin m) (Fin m) ℤ) (hM : ∀ i j, M i j = incidence (u i) (v i) (col j)) :
    |M.det| ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hall : ∀ i, ∑ j, M i j = 0
    · have hzero : M.mulVec (fun _ => (1:ℤ)) = 0 := by
        funext i
        simpa [Matrix.mulVec, dotProduct] using hall i
      rw [Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hzero
        (i := 0) (by simp)]
      decide
    · push Not at hall
      obtain ⟨i, hrow⟩ := hall
      rcases incidence_row_cases col hc (u i) (v i) with hbad | ⟨j, hsparse⟩
      · exact (hrow (by simpa only [hM] using hbad)).elim
      · have hminor := ih (u ∘ i.succAbove) (v ∘ i.succAbove) (col ∘ j.succAbove)
          (hc.comp Fin.succAbove_right_injective) (M.submatrix i.succAbove j.succAbove)
          (fun a b => hM _ _)
        have hentry : |M i j| ≤ 1 := by rw [hM]; exact abs_incidence_le_one _ _ _
        rw [Matrix.det_succ_row M i, Finset.sum_eq_single j]
        · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          simpa using (mul_le_mul hentry hminor (abs_nonneg _) (by decide : (0:ℤ) ≤ 1))
        · intro k _ hk
          rw [hM, hsparse k hk]
          simp
        · simp

/-- Suppose the entries in row i are sums of w i oriented incidences.
The columns need only be injectively labeled; this makes the same estimate
apply to a minor after any columns and rows have been removed. -/
theorem det_incidence_sum {V : Type*} [DecidableEq V] {m : ℕ} (w : Fin m → ℕ)
    (u v : (i : Fin m) → Fin (w i) → V) (col : Fin m → V) (hc : Function.Injective col)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : ∀ i j, M i j = ∑ k : Fin (w i), incidence (u i k) (v i k) (col j)) :
    |M.det| ≤ ∏ i, (w i : ℤ) := by
  classical
  let row (i : Fin m) (k : Fin (w i)) : Fin m → ℤ := fun j => incidence (u i k) (v i k) (col j)
  let single (f : (i : Fin m) → Fin (w i)) : Matrix (Fin m) (Fin m) ℤ := fun i => row i (f i)
  have hsum : M.det = ∑ f : (i : Fin m) → Fin (w i), (single f).det := by
    have rows : M = (fun i => ∑ k, row i k) := by
      ext i j
      simpa only [Finset.sum_apply] using hM i j
    rw [rows]
    exact Matrix.detRowAlternating.toMultilinearMap.map_sum row
  rw [hsum]
  calc
    _ ≤ ∑ f, |(single f).det| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f : (i : Fin m) → Fin (w i), (1:ℤ) := by
      apply Finset.sum_le_sum
      intro f _
      exact det_incidence (fun i => u i (f i)) (fun i => v i (f i)) col hc (single f) (fun _ _ => rfl)
    _ = _ := by simp [Fintype.card_pi]

/-- Each marked row contains a second oriented incidence, so each one costs at most
a factor of two. The other rows may be unit or zero rows through missing endpoints. -/
theorem det_incidence_double {V : Type*} [DecidableEq V] {m : ℕ} (marked : Finset (Fin m))
    (u v u' v' : Fin m → V) (col : Fin m → V) (hc : Function.Injective col)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : ∀ i j, M i j = incidence (u i) (v i) (col j) +
      if i ∈ marked then incidence (u' i) (v' i) (col j) else 0) :
    |M.det| ≤ 2 ^ marked.card := by
  let w (i : Fin m) : ℕ := if i ∈ marked then 2 else 1
  have H := det_incidence_sum w
    (fun i k => if k.val = 0 then u i else u' i)
    (fun i k => if k.val = 0 then v i else v' i) col hc M
  have hm (i j : Fin m) : M i j =
      ∑ k : Fin (w i), incidence (if k.val = 0 then u i else u' i)
        (if k.val = 0 then v i else v' i) (col j) := by
    rw [hM, Fin.sum_univ_eq_sum_range (fun k => incidence (if k=0 then u i else u' i)
      (if k=0 then v i else v' i) (col j))]
    by_cases h : i ∈ marked <;> simp [w, h, Finset.sum_range_succ]
  have hw : ∏ i, (w i : ℤ) = 2^marked.card := by
    simp only [w, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one]
    rw [Fintype.prod_ite_mem marked (fun _ => (2:ℤ))]
    simp
  exact (H hm).trans_eq hw

/-- The same marked-row bound for every cofactor of the original matrix. -/
theorem minor_incidence_double {V : Type*} [DecidableEq V] {m : ℕ}
    (marked : Finset (Fin (m+1))) (u v u' v' col : Fin (m+1) → V)
    (hc : Function.Injective col) (M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (hM : ∀ i j, M i j = incidence (u i) (v i) (col j) +
      if i ∈ marked then incidence (u' i) (v' i) (col j) else 0)
    (a b : Fin (m+1)) : |(M.submatrix a.succAbove b.succAbove).det| ≤ 2^marked.card := by
  let S := Finset.univ.filter (fun i : Fin m => a.succAbove i ∈ marked)
  have hcard : S.card ≤ marked.card := by
    apply Finset.card_le_card_of_injOn a.succAbove
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · exact Fin.succAbove_right_injective.injOn
  have hh := det_incidence_double S (u ∘ a.succAbove) (v ∘ a.succAbove)
    (u' ∘ a.succAbove) (v' ∘ a.succAbove) (col ∘ b.succAbove)
    (hc.comp Fin.succAbove_right_injective) (M.submatrix a.succAbove b.succAbove)
    (fun i j => by simpa [S] using hM (a.succAbove i) (b.succAbove j))
  exact hh.trans (pow_le_pow_right₀ (by decide) hcard)

end Rank142

/- Integer coordinates for a vertex and their cofactor bound. -/

namespace Rank142

open Matrix Finset

theorem cramer_sparse_rhs {s : ℕ} (M : Matrix (Fin (s+1)) (Fin (s+1)) ℤ)
    (G : Finset (Fin (s+1))) (B : ℤ)
    (hminor : ∀ i∈G, ∀ j : Fin (s+1), |(M.submatrix i.succAbove j.succAbove).det| ≤ B) :
    ∀ j, |M.cramer (fun i => if i∈G then 1 else 0) j| ≤ G.card*B := by
  classical
  intro j
  let rhs (i : Fin (s+1)) : ℤ := if i∈G then 1 else 0
  let U := M.updateCol j rhs
  have minor (i : Fin (s+1)) : U.submatrix i.succAbove j.succAbove =
      M.submatrix i.succAbove j.succAbove := by
    ext a b
    exact Matrix.updateCol_ne (Fin.succAbove_ne _ _)
  change |U.det| ≤ _
  rw [Matrix.det_succ_column U j]
  calc
    _ ≤ ∑ i : Fin (s+1), |(-1:ℤ)^((i:ℕ)+(j:ℕ))*U i j*(U.submatrix i.succAbove j.succAbove).det| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (s+1), (if i∈G then B else 0) := by
      apply sum_le_sum
      intro i _
      rw [minor, show U i j = rhs i from Matrix.updateCol_self]
      by_cases hi : i∈G
      · simpa [rhs,hi,abs_mul] using hminor i hi j
      · simp [rhs,hi]
    _ = _ := by simp

theorem complement_pow (m q : ℕ) (hq : q ≤ m+1) : q*2^(m+1-q) ≤ 2^m := by
  cases q with
  | zero => simp
  | succ t =>
    have h : t+1 ≤ 2^t := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    calc
      (t+1)*2^(m+1-(t+1)) ≤ 2^t * 2^(m-t) := by
        simpa using Nat.mul_le_mul_right (2^(m-t)) h
      _ = 2^m := by rw [←pow_add]; congr 1; omega

theorem cramer_cast_point {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (b : Fin m → ℤ) (y : Fin m → ℝ)
    (hy : (fun i j => (M i j : ℝ)) *ᵥ y = fun i => (b i : ℝ)) :
    ∀ j, ((M.cramer b j : ℤ) : ℝ) = (M.det : ℝ) * y j := by
  let f := Int.castRingHom ℝ
  let A := f.mapMatrix M
  have eq : A *ᵥ y = (fun i => (b i : ℝ)) := hy
  have h : A.cramer (fun i => (b i : ℝ)) = A.det • y := by
    rw [←eq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  intro j
  have hc : ((M.cramer b j : ℤ) : ℝ) = A.cramer (fun i => (b i : ℝ)) j := by
    simp only [Matrix.cramer_apply]
    change f _ = _
    rw [RingHom.map_det]
    congr 1
    ext a c
    by_cases hh : c=j
    · subst c; simp [A,f]
    · simp [A,f,Matrix.updateCol_ne hh]
  rw [hc, h]
  change A.det * y j = _
  rw [show A.det = (M.det:ℝ) from (f.map_det M).symm]

end Rank142

/- Integer representatives for a real solution of a sparse incidence system. -/

namespace Rank142

open Matrix Finset

/-- Cramer's rule converts the given point into an integer point after multiplying
by the absolute determinant. Its coordinates are bounded using the gap-row cofactors. -/
theorem bounded_integer_point {V : Type*} [DecidableEq V] {s : ℕ}
    (G : Finset (Fin (s+1))) (u v u' v' col : Fin (s+1) → V)
    (hc : Function.Injective col) (M : Matrix (Fin (s+1)) (Fin (s+1)) ℤ)
    (hM : ∀ i j, M i j = incidence (u i) (v i) (col j) +
      if i ∈ Gᶜ then incidence (u' i) (v' i) (col j) else 0)
    (y : Fin (s+1) → ℝ)
    (hy : (fun i j => (M i j : ℝ)) *ᵥ y = fun i => if i ∈ G then 1 else 0)
    (hdet : M.det ≠ 0) :
    ∃ z : Fin (s+1) → ℤ, (∀ i, (z i : ℝ) = |(M.det : ℝ)| * y i) ∧
      ∀ i, z i ≤ 2^s := by
  let b (i : Fin (s+1)) : ℤ := if i ∈ G then 1 else 0
  have hcast := cramer_cast_point M b y (by simpa [b, apply_ite] using hy)
  have hcof := cramer_sparse_rhs M G (2^Gᶜ.card)
    (fun i _ j => minor_incidence_double Gᶜ u v u' v' col hc M hM i j)
  have hG : G.card ≤ s+1 := by simpa using G.card_le_univ
  have hsize : (G.card : ℤ) * 2^Gᶜ.card ≤ 2^s := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact_mod_cast complement_pow s G.card hG
  have hbound (j) : |M.cramer b j| ≤ 2^s := (hcof j).trans hsize
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · refine ⟨fun i => -M.cramer b i, ?_, ?_⟩
    · intro i
      have hn : (M.det : ℝ) < 0 := by exact_mod_cast hneg
      rw [Int.cast_neg, hcast i, abs_of_neg hn, neg_mul]
    · intro i
      exact (neg_le_abs _).trans (hbound i)
  · refine ⟨M.cramer b, ?_, ?_⟩
    · intro i
      have hp : (0 : ℝ) < M.det := by exact_mod_cast hpos
      rw [abs_of_pos hp, hcast i]
    · intro i
      exact (le_abs_self _).trans (hbound i)

end Rank142

/- Vertices of a feasible finite system of linear inequalities with no common
line of feasible directions, over an arbitrary linearly ordered field. -/

namespace Cross142
open Finset Matrix

theorem vertex_tight {K V E G : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [Fintype G]
    (e : E→V→ₗ[K] K) (g : G→V→ₗ[K] K)
    (sep : ∀ v : V, (∀ i, e i v=0) → (∀ j, g j v=0) → v=0)
    (x : V) (xe : ∀ i, e i x=0) (xg : ∀ j, 1≤g j x) :
    ∃ y : V, (∀ i, e i y=0) ∧ (∀ j, 1≤g j y) ∧
      ∀ v : V, (∀ i, e i v=0) → (∀ j, g j y=1 → g j v=0) → v=0 := by
  classical
  let feasible (u : V) := (∀ i, e i u=0) ∧ (∀ j,1≤g j u)
  let tight (u : V) := univ.filter (fun j => g j u=1)
  let scores := (range (Fintype.card G+1)).filter (fun k => ∃ u, feasible u ∧ (tight u).card=k)
  have memscore (u : V) (hu : feasible u) : (tight u).card∈scores := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),u,hu,rfl⟩
  have ne : scores.Nonempty := ⟨_,memscore x ⟨xe,xg⟩⟩
  obtain ⟨y,hy,hymax⟩ := (mem_filter.mp (scores.max'_mem ne)).2
  refine ⟨y,hy.1,hy.2,?_⟩
  intro v ve vt
  by_contra hv
  obtain ⟨k,hk⟩ : ∃ k, g k v≠0 := by
    by_contra! h
    exact hv (sep v ve h)
  obtain ⟨w,we,wt,down⟩ : ∃ w : V, (∀ i, e i w=0) ∧
      (∀ j, g j y=1 → g j w=0) ∧ (∃ j, g j w<0) := by
    rcases lt_or_gt_of_ne hk with h|h
    · exact ⟨v,ve,vt,k,h⟩
    · exact ⟨-v,by simp [ve],fun j hj => by simp [vt j hj],k,by simpa using h⟩
  let D := univ.filter fun j => g j w<0
  let ratio (j : G) := (g j y-1)/(-g j w)
  let times := D.image ratio
  obtain ⟨j₀,h₀⟩ := down
  have ne' : times.Nonempty := ⟨_,mem_image_of_mem ratio (mem_filter.mpr ⟨mem_univ j₀,h₀⟩)⟩
  let t := times.min' ne'
  obtain ⟨k,hk,he⟩ := mem_image.mp (times.min'_mem ne')
  have fall : g k w<0 := (mem_filter.mp hk).2
  change ratio k=t at he
  have tpos : 0≤t := by
    rw [←he]
    exact div_nonneg (sub_nonneg.mpr (hy.2 k)) (le_of_lt (neg_pos.mpr fall))
  let z := y+t • w
  have eqval (j : G) : g j z = g j y+t*g j w := by simp [z]
  have hz : feasible z := by
    refine ⟨fun i => by simp [z,hy.1 i,we i],fun j => ?_⟩
    rw [eqval]
    by_cases h : g j w<0
    · have hr : t ≤ ratio j := times.min'_le _ (mem_image_of_mem ratio (mem_filter.mpr ⟨mem_univ j,h⟩))
      have h' := (le_div_iff₀ (neg_pos.mpr h)).mp hr
      linarith
    · linarith only [hy.2 j,mul_nonneg tpos (le_of_not_gt h)]
  have keep : tight y ⊆ tight z := by
    intro j hj
    have active := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ j,by rw [eqval,wt j active,active,mul_zero,add_zero]⟩
  have knew : k∈tight z := by
    apply mem_filter.mpr
    refine ⟨mem_univ k,?_⟩
    have h' := (eq_div_iff (neg_ne_zero.mpr fall.ne)).mp he.symm
    rw [eqval]
    linarith
  have kold : k∉tight y := fun h => fall.ne (wt k (mem_filter.mp h).2)
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨keep,fun h => kold (h.symm ▸ knew)⟩)
  have hle := scores.le_max' _ (memscore z hz)
  omega

end Cross142

/- A nonsingular square minor of tight equations, chosen from the original
integer or rational row labels without replacing them by linear combinations. -/

namespace Cross142
open Matrix

theorem vertex_matrix {K E G : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite E] [Fintype G] {m : ℕ} (e : E→Fin m→K) (g : G→Fin m→K)
    (sep : ∀ v : Fin m→K, (∀ i, e i ⬝ᵥ v=0) → (∀ j, g j ⬝ᵥ v=0) → v=0)
    (x : Fin m→K) (xe : ∀ i, e i ⬝ᵥ x=0) (xg : ∀ j, 1≤g j ⬝ᵥ x) :
    ∃ y : Fin m→K, ∃ sel : Fin m→E⊕G, (∀ i, e i ⬝ᵥ y=0) ∧ (∀ j, 1≤g j ⬝ᵥ y) ∧
      (∀ i j, sel i=Sum.inr j → g j ⬝ᵥ y=1) ∧
        (Matrix.of (fun i => Sum.elim e g (sel i))).det≠0 := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨y,ye,yg,kernel⟩ := vertex_tight (fun i => dotProductBilin K K (e i))
    (fun j => dotProductBilin K K (g j)) sep x xe xg
  let T := {t : E⊕G // ∀ j, t=Sum.inr j → g j ⬝ᵥ y=1}
  let A : Matrix T (Fin m) K := Matrix.of (fun t => Sum.elim e g t.val)
  have kz : ∀ v, A *ᵥ v=0 → v=0 := by
    intro v h
    apply kernel v
    · intro i
      exact congrFun h (⟨Sum.inl i,fun j hj => by cases hj⟩ : T)
    · intro j hj
      exact congrFun h (⟨Sum.inr j,fun k hk => by cases hk; exact hj⟩ : T)
  have hi : Function.Injective A.mulVec := by
    change Function.Injective A.mulVecLin
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr kz)
  have hc : LinearIndependent K A.transpose.row := Matrix.mulVec_injective_iff.mp hi
  have hr : A.rank=m := by simpa only [Matrix.rank_transpose,Fintype.card_fin] using hc.rank_matrix
  let s := Set.range A.row
  have dim : Module.finrank K (Submodule.span K s)=m := A.rank_eq_finrank_span_row.symm.trans hr
  have select := Submodule.exists_fun_fin_finrank_span_eq K s
  rw [dim] at select
  obtain ⟨f,hf,_,ind⟩ := select
  choose member witness using hf
  let sel (i : Fin m) := (member i).val
  refine ⟨y,sel,ye,yg,fun i => (member i).property,?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  change LinearIndependent K (fun i => Sum.elim e g (sel i))
  have each (i : Fin m) : Sum.elim e g (sel i)=f i := witness i
  simpa only [each] using ind

end Cross142

/- Select tight integer row labels for an ordered real support. -/

namespace Rank142

open Matrix Finset

def anchor {m : ℕ} {K : Type*} [Zero K] (v : Fin m → K) : Fin (m+1) → K :=
  Fin.cases 0 v

theorem incidence_dot {m : ℕ} (a b : Fin (m+1)) (v : Fin m → ℝ) :
    (fun j : Fin m => (incidence a b j.succ : ℝ)) ⬝ᵥ v = anchor v a - anchor v b := by
  have point (p : Fin (m+1)) :
      (∑ j : Fin m, ((if j.succ=p then (1:ℝ) else 0) * v j)) = anchor v p := by
    cases p using Fin.cases with
    | zero => simp [anchor]
    | succ p => simp [anchor,ite_mul]
  simp only [dotProduct,incidence,Int.cast_sub,Int.cast_ite,Int.cast_one, Int.cast_zero,
    sub_mul,sum_sub_distrib]
  rw [point,point]

theorem anchor_diff {m : ℕ} (x : Fin (m+1)→ℝ) (t : ℝ) (i : Fin (m+1)) :
    anchor (fun j => (x j.succ-x 0)/t) i = (x i-x 0)/t := by
  cases i using Fin.cases <;> simp [anchor]

theorem gap_separates {m : ℕ} (v : Fin m→ℝ)
    (hg : ∀ i : Fin m, anchor v i.succ-anchor v i.castSucc=0) : v=0 := by
  have h : ∀ i : Fin (m+1), anchor v i=0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h := hg i
      rw [ih] at h
      simpa using h
  exact funext (fun i => h i.succ)

theorem select_rows {s : ℕ} {E : Type*} [Finite E]
    (a b c d : E → Fin (s+2)) (x : Fin (s+2) → ℝ) (hx : StrictMono x)
    (he : ∀ i, x (a i)-x (b i)+(x (c i)-x (d i))=0) :
    let eqrow (i : E) (j : Fin (s+1)) :=
      incidence (a i) (b i) j.succ + incidence (c i) (d i) j.succ
    let gaprow (i j : Fin (s+1)) := incidence i.succ i.castSucc j.succ
    ∃ (y : Fin (s+1)→ℝ) (sel : Fin (s+1) → E ⊕ Fin (s+1)),
      (∀ i, anchor y (a i)-anchor y (b i)+(anchor y (c i)-anchor y (d i))=0) ∧
      (∀ i : Fin (s+1), 1 ≤ anchor y i.succ-anchor y i.castSucc) ∧
      (∀ i j, sel i=Sum.inr j → anchor y j.succ-anchor y j.castSucc=1) ∧
      (Matrix.of (fun i j => ((Sum.elim eqrow gaprow (sel i) j : ℤ):ℝ))).det ≠ 0 := by
  classical
  intro eqrow gaprow
  let e (i : E) (j : Fin (s+1)) : ℝ := eqrow i j
  let g (i j : Fin (s+1)) : ℝ := gaprow i j
  have ed (i : E) (v : Fin (s+1)→ℝ) : e i ⬝ᵥ v =
      anchor v (a i)-anchor v (b i)+(anchor v (c i)-anchor v (d i)) := by
    change (fun j : Fin (s+1) => ((incidence (a i) (b i) j.succ + incidence (c i) (d i) j.succ : ℤ) : ℝ)) ⬝ᵥ v=_
    simp only [Int.cast_add,dotProduct,add_mul,sum_add_distrib]
    exact congrArg₂ (·+·) (incidence_dot _ _ _) (incidence_dot _ _ _)
  have gd (i : Fin (s+1)) (v : Fin (s+1)→ℝ) :
      g i ⬝ᵥ v=anchor v i.succ-anchor v i.castSucc := incidence_dot _ _ _
  let δ (i : Fin (s+1)) := x i.succ-x i.castSucc
  obtain ⟨j, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (s+1))) δ Finset.univ_nonempty
  have hj : 0<δ j := sub_pos.mpr (hx Fin.castSucc_lt_succ)
  let v (i : Fin (s+1)) := (x i.succ-x 0)/δ j
  have hv (p) : anchor v p = (x p-x 0)/δ j := anchor_diff x (δ j) p
  obtain ⟨y,sel,hye,hyg,hys,hn⟩ := Cross142.vertex_matrix e g
    (fun v _ h => gap_separates v (fun i => (gd i v).symm.trans (h i))) v
    (fun i => by rw [ed,hv,hv,hv,hv]; field_simp [ne_of_gt hj]; linarith [he i])
    (fun i => by
      rw [gd,hv,hv,←sub_div,le_div_iff₀ hj]
      have hh := hmin i (Finset.mem_univ i)
      change x j.succ-x j.castSucc ≤ x i.succ-x i.castSucc at hh
      linarith)
  refine ⟨y,sel,fun i => (ed i y).symm.trans (hye i),fun i => (hyg i).trans_eq (gd i y),
    fun i j hs => (gd j y).symm.trans (hys i j hs),?_⟩
  have hh : Matrix.of (fun i j => ((Sum.elim eqrow gaprow (sel i) j : ℤ):ℝ)) =
      Matrix.of (fun i => Sum.elim e g (sel i)) := by
    ext i j
    change ((Sum.elim eqrow gaprow (sel i) j : ℤ):ℝ) = Sum.elim e g (sel i) j
    cases sel i <;> rfl
  rw [hh]
  exact hn

end Rank142

/- Order-preserving compression for finite additive relations. -/

namespace Rank142

open Matrix Finset

theorem compress_relations {s : ℕ} {E : Type*} [Finite E]
    (a b c d : E → Fin (s+2)) (x : Fin (s+2)→ℝ) (hx : StrictMono x)
    (he : ∀ i, x (a i)-x (b i)+(x (c i)-x (d i))=0) :
    ∃ z : Fin (s+2)→ℤ, StrictMono z ∧ z 0=0 ∧ (∀ i, z i≤2^s) ∧
      ∀ i, z (a i)-z (b i)+(z (c i)-z (d i))=0 := by
  classical
  let eqrow (i : E) (j : Fin (s+1)) :=
    incidence (a i) (b i) j.succ + incidence (c i) (d i) j.succ
  let gaprow (i j : Fin (s+1)) := incidence i.succ i.castSucc j.succ
  obtain ⟨y,sel,hey,hgy,hs,hdet⟩ := select_rows a b c d x hx he
  let G := Finset.univ.filter fun i => (sel i).isRight
  let M : Matrix (Fin (s+1)) (Fin (s+1)) ℤ := Matrix.of fun i => Sum.elim eqrow gaprow (sel i)
  let u (i) := Sum.elim a (fun t => t.succ) (sel i)
  let v (i) := Sum.elim b (fun t => t.castSucc) (sel i)
  let u' (i) := Sum.elim c (fun _ => (0 : Fin (s+2))) (sel i)
  let v' (i) := Sum.elim d (fun _ => (0 : Fin (s+2))) (sel i)
  have hm (i j) : M i j = incidence (u i) (v i) j.succ +
      if i∈Gᶜ then incidence (u' i) (v' i) j.succ else 0 := by
    cases h : sel i <;> simp [M,u,v,u',v',G,h,eqrow,gaprow]
  have hd : M.det ≠ 0 := by
    have hd' : (((Int.castRingHom ℝ).mapMatrix M).det) ≠ 0 := hdet
    rw [←RingHom.map_det] at hd'
    exact fun h => hd' (by simp [h])
  have hpos : (0:ℝ) < |(M.det:ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  have hmy : (fun i j => (M i j:ℝ)) *ᵥ y = fun i => if i∈G then 1 else 0 := by
    funext i
    change (fun j => (Sum.elim eqrow gaprow (sel i) j :ℝ)) ⬝ᵥ y = _
    cases h : sel i with
    | inl l =>
      have H : i∉G := by simp [G,h]
      rw [if_neg H]
      change (fun j : Fin (s+1) => ((incidence (a l) (b l) j.succ + incidence (c l) (d l) j.succ : ℤ):ℝ)) ⬝ᵥ y = 0
      simp only [Int.cast_add, dotProduct, add_mul, sum_add_distrib]
      exact (congrArg₂ (·+·) (incidence_dot _ _ _) (incidence_dot _ _ _)).trans (hey l)
    | inr j =>
      have H : i∈G := by simp [G,h]
      rw [if_pos H]
      exact (incidence_dot _ _ _).trans (hs i j h)
  obtain ⟨z,hz,hb⟩ := bounded_integer_point G u v u' v' Fin.succ (Fin.succ_injective _) M hm y hmy hd
  have val (i : Fin (s+2)) :
      ((anchor z i : ℤ) : ℝ) = |(M.det:ℝ)| * anchor y i := by
    cases i using Fin.cases with
    | zero => simp [anchor]
    | succ i => exact hz i
  refine ⟨anchor z, Fin.strictMono_iff_lt_succ.mpr (fun i => ?_),rfl,?_,?_⟩
  · have hh : anchor y i.castSucc < anchor y i.succ := by linarith [hgy i]
    have := mul_lt_mul_of_pos_left hh hpos
    rw [←val,←val] at this
    exact_mod_cast this
  · intro i
    cases i using Fin.cases with
    | zero => change (0:ℤ) ≤ 2^s; positivity
    | succ i => exact hb i
  · intro i
    apply Int.cast_injective (α:=ℝ)
    simp only [Int.cast_add,Int.cast_sub,Int.cast_zero,val]
    linear_combination |(M.det:ℝ)| * hey i

/-- Every n-point ordered real support has a strictly increasing integer model
of diameter at most 2^(n-2) preserving every equality of two pair sums. -/
theorem compress_pair_sums (s : ℕ) (x : Fin (s+2)→ℝ) (hx : StrictMono x) :
    ∃ z : Fin (s+2)→ℤ, StrictMono z ∧ z 0=0 ∧ (∀ i, z i≤2^s) ∧
      ∀ i j k l, x i + x j = x k + x l → z i + z j = z k + z l := by
  let E := {p : Fin (s+2) × Fin (s+2) × Fin (s+2) × Fin (s+2) //
    x p.1 + x p.2.1 = x p.2.2.1 + x p.2.2.2}
  obtain ⟨z,hz,h₀,hb,hh⟩ := compress_relations
    (fun p : E => p.val.1) (fun p => p.val.2.2.1)
    (fun p => p.val.2.1) (fun p => p.val.2.2.2) x hx (fun p => by linarith [p.property])
  refine ⟨z,hz,h₀,hb,?_⟩
  intro i j k l he
  have h := hh (⟨(i,j,k,l),he⟩ : E)
  change z i-z k+(z j-z l)=0 at h
  linarith

end Rank142

/- The dyadic support forces exponential diameter for every increasing
integer realization preserving its midpoint equations. -/

namespace Rank142

theorem doubling_sharp (s : ℕ) :
    ∃ x : Fin (s+2)→ℤ, StrictMono x ∧ x 0=0 ∧ x (Fin.last (s+1))=2^s ∧
      ∀ z : Fin (s+2)→ℤ, StrictMono z →
        (∀ i j k, x i+x k=2*x j → z i+z k=2*z j) →
        2^s ≤ z (Fin.last (s+1))-z 0 := by
  let x (i : Fin (s+2)) : ℤ := if i.val=0 then 0 else 2^(i.val-1)
  have start : x 0=0 := by simp [x]
  have atpos (k : ℕ) (hk : k ≤ s) : x ⟨k+1,by omega⟩=2^k := by simp [x]
  have ordered : StrictMono x := by
    intro i j ij
    have lt : i.val<j.val := ij
    by_cases hi : i.val=0
    · simp only [x,hi,if_pos,if_neg (show j.val≠0 by omega)]
      positivity
    · simp only [x,if_neg hi,if_neg (show j.val≠0 by omega)]
      exact pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (by omega)
  refine ⟨x,ordered,start,atpos s le_rfl,?_⟩
  intro z orderedZ keep
  let delta := z (1 : Fin (s+2))-z 0
  have pos : 0<delta := sub_pos.mpr (orderedZ (by exact Fin.mk_lt_mk.mpr (by simp)))
  have forced (k : ℕ) (hk : k ≤ s) : z ⟨k+1,by omega⟩-z 0=2^k*delta := by
    induction k with
    | zero => simp [delta]
    | succ k ih =>
      have hk' : k ≤ s := by omega
      have hx : x 0 + x ⟨(k+1)+1,by omega⟩ = 2*x ⟨k+1,by omega⟩ := by
        rw [start,atpos _ hk,atpos _ hk',zero_add,pow_succ,mul_comm]
      have hz := keep _ _ _ hx
      rw [pow_succ]
      linarith only [hz,ih hk']
  change 2^s ≤ z ⟨s+1,by omega⟩-z 0
  rw [forced s le_rfl]
  exact le_mul_of_one_le_right (by positivity) (by omega)

end Rank142

/- Exact finite testing of universal independence thresholds on ordered
supports when their midpoint systems have bounded integer models. -/

namespace Rank142

/-- One-way preservation of midpoints suffices to test the minimum possible
size of a largest progression-free subset. The right-hand side has only
finitely many supports and finitely many candidate independent sets. -/
theorem finite_search_iff (s L r : ℕ)
    (model : ∀ x : Fin (s+2)→ℝ, StrictMono x → ∃ z : Fin (s+2)→ℤ,
      StrictMono z ∧ z 0=0 ∧ (∀ i, z i≤(L:ℤ)) ∧
      ∀ i j k, x i+x k=2*x j → z i+z k=2*z j) :
    let good := fun (P : Fin (s+2)→Fin (s+2)→Fin (s+2)→Prop) =>
      ∃ S : Finset (Fin (s+2)), r≤S.card ∧
        ∀ i∈S, ∀ j∈S, ∀ k∈S, i<j → j<k → ¬P i j k
    (∀ x : Fin (s+2)→ℝ, StrictMono x → good (fun i j k => x i+x k=2*x j)) ↔
      ∀ w : Fin (s+2)→Fin (L+1), StrictMono w → (w 0).val=0 →
        good (fun i j k => (w i).val+(w k).val=2*(w j).val) := by
  intro good
  constructor
  · intro all w hw _
    let x (i : Fin (s+2)) : ℝ := (w i).val
    have hx : StrictMono x := fun i j h => by dsimp only [x]; exact_mod_cast (show (w i).val<(w j).val from hw h)
    obtain ⟨S,hS,free⟩ := all x hx
    exact ⟨S,hS,fun i hi j hj k hk ij jk he => free i hi j hj k hk ij jk (by dsimp only [x]; exact_mod_cast he)⟩
  · intro all x hx
    obtain ⟨z,hz,zero,bound,mid⟩ := model x hx
    have nonneg (i : Fin (s+2)) : 0≤z i := zero ▸ hz.monotone (Fin.zero_le i)
    let w (i : Fin (s+2)) : Fin (L+1) := ⟨(z i).toNat,by have := bound i; omega⟩
    have recover (i : Fin (s+2)) : ((w i).val:ℤ)=z i := Int.toNat_of_nonneg (nonneg i)
    have hw : StrictMono w := by
      intro i j h
      change (w i).val<(w j).val
      exact_mod_cast (show ((w i).val:ℤ)<((w j).val:ℤ) from (recover i) ▸ (recover j) ▸ hz h)
    obtain ⟨S,hS,free⟩ := all w hw (by dsimp [w]; rw [zero]; rfl)
    refine ⟨S,hS,fun i hi j hj k hk ij jk he => free i hi j hj k hk ij jk ?_⟩
    have eq := mid i j k he
    rw [←recover i,←recover k,←recover j] at eq
    exact_mod_cast eq

end Rank142

namespace Rank142

/-- The smallest diameter of a universal integer model for midpoint equations
on s+2 ordered real points is exactly 2^s. -/
theorem universal_diameter_iff (s L : ℕ) :
    (∀ x : Fin (s+2)→ℝ, StrictMono x → ∃ z : Fin (s+2)→ℤ, StrictMono z ∧
      z (Fin.last (s+1))-z 0 ≤ L ∧ ∀ i j k, x i+x k=2*x j → z i+z k=2*z j)
      ↔ 2^s ≤ L := by
  constructor
  · intro h
    obtain ⟨x,hx,_,_,hsharp⟩ := doubling_sharp s
    have ax : StrictMono (fun i => (x i : ℝ)) := fun i j hij => by change (x i:ℝ)<(x j:ℝ); exact_mod_cast hx hij
    obtain ⟨z,hz,hb,hm⟩ := h (fun i => (x i:ℝ)) ax
    have := (hsharp z hz (fun i j k e => hm i j k (by exact_mod_cast e))).trans hb
    exact_mod_cast this
  · intro h x hx
    obtain ⟨z,hz,h0,hb,hpair⟩ := compress_pair_sums s x hx
    refine ⟨z,hz,?_,?_⟩
    · rw [h0,sub_zero]
      exact (hb _).trans (by exact_mod_cast h)
    · intro i j k e
      simpa [two_mul] using hpair i k j j (by simpa [two_mul] using e)

/-- Exact finite range for testing every ordered real support at a given size. -/
theorem finite_search (s r : ℕ) :
    let good := fun (P : Fin (s+2)→Fin (s+2)→Fin (s+2)→Prop) =>
      ∃ S : Finset (Fin (s+2)), r≤S.card ∧
        ∀ i∈S, ∀ j∈S, ∀ k∈S, i<j → j<k → ¬P i j k
    (∀ x : Fin (s+2)→ℝ, StrictMono x → good (fun i j k => x i+x k=2*x j)) ↔
      ∀ w : Fin (s+2)→Fin (2^s+1), StrictMono w → (w 0).val=0 →
        good (fun i j k => (w i).val+(w k).val=2*(w j).val) := by
  apply finite_search_iff s (2^s) r
  intro x hx
  obtain ⟨z,hz,h0,hb,hpair⟩ := compress_pair_sums s x hx
  refine ⟨z,hz,h0,by exact_mod_cast hb,?_⟩
  intro i j k e
  simpa [two_mul] using hpair i k j j (by simpa [two_mul] using e)

end Rank142
