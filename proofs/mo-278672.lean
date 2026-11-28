import OMAStatements.S_mo_278672

namespace OMA.S_mo_278672
open Matrix Finset

private lemma weighted_walk_pos {n : ℕ} {G : SimpleGraph (Fin n)} (A : Mat n)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i j, G.Adj i j → 0 < A i j)
    {i j : Fin n} (w : G.Walk i j) : 0 < (A ^ w.length) i j := by
  have hpow (k : ℕ) (i j : Fin n) : 0 ≤ (A ^ k) i j := by
    induction k generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih _ _) (hn _ _)
  induction w with
  | nil => simp
  | @cons i j k hij w ih =>
    rw [SimpleGraph.Walk.length_cons,pow_succ',Matrix.mul_apply]
    exact (mul_pos (ha _ _ hij) ih).trans_le
      (single_le_sum (fun l _ => mul_nonneg (hn i l) (hpow w.length l k)) (mem_univ j))

lemma bipartite_of_oddDiagonal {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ A : Mat n,pattern G A → ¬ A.IsSymm → oddDiagonal A) : G.IsBipartite := by
  classical
  apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
  intro i w
  by_cases he : ∃ u v, G.Adj u v
  · let A : Mat n := fun i j => if G.Adj i j then (i.val:ℝ)+1 else 0
    have ha (i j : Fin n) (hij : G.Adj i j) : 0 < A i j := by simp [A,hij]; positivity
    have hn (i j : Fin n) : 0 ≤ A i j := by dsimp [A]; split <;> positivity
    have hp : pattern G A := by
      intro i j
      by_cases hij : G.Adj i j
      · exact ⟨fun _ => hij,fun _ => (ha i j hij).ne'⟩
      · simp [A,hij]
    obtain ⟨u,v,huv⟩:=he
    have hns : ¬ A.IsSymm := by
      intro hs
      have heq := congrFun (congrFun hs u) v
      change A v u=A u v at heq
      simp only [A,huv,huv.symm,if_true,add_left_inj] at heq
      have heq' : v.val=u.val := by exact_mod_cast heq
      exact huv.ne (Fin.ext heq'.symm)
    apply Nat.not_odd_iff_even.mp
    rintro ⟨k,hk⟩
    have hpos := weighted_walk_pos A hn ha w
    rw [hk,h A hp hns k i] at hpos
    exact lt_irrefl _ hpos
  · cases w with
    | nil => simp
    | cons huv _ => exact (he ⟨_,_,huv⟩).elim

end OMA.S_mo_278672

namespace OMA.S_mo_278672
open Matrix Finset
lemma bipartite_suffices {n} (G : SimpleGraph (Fin n)) (A : Mat n)
    (hg : G.IsBipartite) (h : pattern G A) : oddDiagonal A ∧ reflected (numRange A) := by
  obtain ⟨c⟩ := hg
  let e (i : Fin n) : ℝ := if c i=0 then 1 else -1
  have opposite (i j : Fin n) (hij : A i j≠0) : e i = -e j := by
    have hd : c i≠c j := c.valid ((h i j).mp hij)
    dsimp [e]
    generalize c i=a at hd ⊢
    generalize c j=b at hd ⊢
    fin_cases a <;> fin_cases b <;> first | exact (hd rfl).elim | norm_num
  have esq (i : Fin n) : e i * e i = 1 := by simp [e]; split_ifs <;> norm_num
  let D := Matrix.diagonal e
  have dd : D*D=1 := by
    change diagonal e*diagonal e=1
    rw [diagonal_mul_diagonal]
    simp only [esq]; exact diagonal_one
  have negA : D*A*D = -A := by
    ext i j
    change (diagonal e*A*diagonal e) i j= -A i j
    rw [mul_diagonal,diagonal_mul]
    by_cases h0 : A i j=0
    · simp [h0]
    · rw [opposite i j h0]
      linear_combination -A i j * esq j
  constructor
  · have hp (m : ℕ) : D*A^m*D=(-A)^m := by
      induction m with
      | zero => simpa using dd
      | succ m ih =>
        rw [pow_succ,pow_succ,←ih,←negA]
        calc D*(A^m*A)*D = D*A^m*(D*D)*A*D := by rw [dd,mul_one,Matrix.mul_assoc D (A^m) A]
             _ = D*A^m*D*(D*A*D) := by noncomm_ring
    intro k i
    have he := congrFun (congrFun (hp (2*k+1)) i) i
    change (diagonal e*A^(2*k+1)*diagonal e) i i=(( -A)^(2*k+1)) i i at he
    rw [mul_diagonal,diagonal_mul,neg_pow] at he
    simp only [pow_add,pow_mul,neg_one_sq,one_pow,pow_one,one_mul,neg_one_mul,Matrix.neg_apply] at he
    simp only [pow_add,pow_mul,pow_one] at ⊢
    nlinarith [congrArg (fun a => a*((A^2)^k*A) i i) (esq i)]
  · intro z hz
    obtain ⟨x,hx,he⟩ := hz
    let y (i : Fin n) : ℂ := e i * star (x i)
    have hn : y≠0 := by
      intro hy
      apply hx
      funext i
      have h0 := congrArg star (congrFun hy i)
      by_cases hh : c i=0 <;> simpa [y,e,hh] using h0
    have den : star y ⬝ᵥ y = star (star x ⬝ᵥ x) := by
      simp only [dotProduct,star_sum]
      apply sum_congr rfl
      intro i _
      by_cases hh : c i=0 <;> simp [y,e,hh]
    have num : star y ⬝ᵥ ((A.map Complex.ofReal)*ᵥy) =
        -star (star x ⬝ᵥ ((A.map Complex.ofReal)*ᵥx)) := by
      simp only [dotProduct,mulVec,Finset.mul_sum,star_sum,←sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      change star (y i)*(↑(A i j)*y j) = -star (star (x i)*(↑(A i j)*x j))
      by_cases h0 : A i j=0
      · simp [h0]
      · have he' := opposite i j h0
        by_cases hi : c i=0 <;> by_cases hj : c j=0 <;>
          norm_num [e,hi,hj] at he' <;> simp [y,e,hi,hj]
    exact ⟨y,hn,by rw [num,he,den,star_mul']; ring⟩
end OMA.S_mo_278672

namespace OMA.S_mo_278672
open Matrix
private lemma example_pattern :
    pattern ⊤ exampleA ∧ ¬exampleA.IsSymm ∧
    (∀ i j,exampleA i j≠0 ↔ exampleA j.rev i.rev≠0) ∧
    (∃ B : Mat 3, pattern ⊤ B ∧ ¬B.IsSymm ∧ ¬oddDiagonal B) := by
  have hp : pattern ⊤ exampleA := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleA,SimpleGraph.top_adj,Fin.ext_iff]
  have hns : ¬exampleA.IsSymm := by
    intro h
    have e := h.apply 0 1
    norm_num [exampleA] at e
  refine ⟨hp,hns,?_,?_⟩
  · intro i j
    rw [hp,hp]
    simp [ne_comm]
  · let B : Mat 3 := fun i j => |exampleA i j|
    refine ⟨B,fun i j => by simpa [B] using hp i j,?_,?_⟩
    · intro h
      have e := h.apply 0 1
      norm_num [B,exampleA] at e
    · intro h
      have h₀ := h 1 0
      change (B^3) 0 0=0 at h₀
      rw [pow_succ,pow_succ,pow_one] at h₀
      simp only [Matrix.mul_apply,Fin.sum_univ_three] at h₀
      norm_num [B,show exampleA 0 0=0 from rfl,show exampleA 0 1=6 from rfl,
        show exampleA 0 2=2 from rfl,show exampleA 1 0= -2 from rfl,show exampleA 1 1=0 from rfl,
        show exampleA 1 2=1 from rfl,show exampleA 2 0=2 from rfl,show exampleA 2 1=3 from rfl,
        show exampleA 2 2=0 from rfl] at h₀
end OMA.S_mo_278672

namespace OMA.S_mo_278672
open Matrix Finset
private lemma example_cube : exampleA^3 = (-5:ℝ) • exampleA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ,Matrix.mul_apply,Fin.sum_univ_succ,exampleA,Matrix.smul_apply]
private lemma example_odd : oddDiagonal exampleA := by
  have h (k : ℕ) : exampleA^(2*k+1)=((-5:ℝ)^k) • exampleA := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add,ih,Matrix.smul_mul,
        show exampleA*exampleA^2=exampleA^3 from (pow_succ' exampleA 2).symm,example_cube,
        smul_smul,pow_succ]
  intro k i
  rw [h,Matrix.smul_apply]
  fin_cases i <;> norm_num [exampleA]
private lemma example_range : (4:ℂ)∈numRange exampleA ∧ (-4:ℂ)∉numRange exampleA := by
  constructor
  · refine ⟨fun _ => 1,fun h => ?_,?_⟩
    · have := congrFun h 0
      norm_num at this
    · norm_num [dotProduct,mulVec,Fin.sum_univ_succ,exampleA,map_apply,star_apply]
  · rintro ⟨x,hx,h⟩
    have hh := congrArg Complex.re h
    change (star x ⬝ᵥ ((exampleA.map Complex.ofReal) *ᵥ x)).re =
      ((-4:ℂ)*(star x ⬝ᵥ x)).re at hh
    simp only [dotProduct,mulVec,Fin.sum_univ_three,map_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] at hh
    norm_num [show exampleA 0 0=0 from rfl,show exampleA 0 1=6 from rfl,
      show exampleA 0 2=2 from rfl,show exampleA 1 0= -2 from rfl,show exampleA 1 1=0 from rfl,
      show exampleA 1 2=1 from rfl,show exampleA 2 0=2 from rfl,show exampleA 2 1=3 from rfl,
      show exampleA 2 2=0 from rfl] at hh
    have hp : 0 < (x 0).re^2+(x 1).re^2+(x 2).re^2+(x 0).im^2+(x 1).im^2+(x 2).im^2 := by
      obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
        by_contra! hn
        exact hx (funext hn)
      have ht := sum_pos' (s:=univ) (f:=fun i => Complex.normSq (x i))
        (fun j _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩
      simp only [Fin.sum_univ_three,Complex.normSq_apply] at ht
      nlinarith only [ht]
    nlinarith [sq_nonneg ((x 0).re+(x 1).re+(x 2).re),sq_nonneg ((x 0).im+(x 1).im+(x 2).im)]
end OMA.S_mo_278672

open OMA.S_mo_278672
theorem OMA.solution : type_of% @OMA.S_mo_278672.main := by
  refine ⟨fun _ G => ⟨fun hg A hp _ => (bipartite_suffices G A hg hp).1,bipartite_of_oddDiagonal G⟩,
    fun _ G A hg hp => (bipartite_suffices G A hg hp).2,?_,?_,?_⟩
  · exact OMA.S_mo_278672.example_pattern
  · exact OMA.S_mo_278672.example_odd
  · exact OMA.S_mo_278672.example_range
