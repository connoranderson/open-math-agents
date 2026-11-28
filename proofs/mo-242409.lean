import OMAStatements.S_mo_242409
namespace OMA.S_mo_242409
open Matrix Finset
open scoped Matrix.Norms.L2Operator
private lemma entry {m n : ℕ} (C : Rect m n) (a b) (i j) :
    masked C a b i j=(sign (a i)+sign (b j))*C i j := by simp [masked];ring
private lemma survives {m n : ℕ} (C : Rect m n) (a b) (i j) :
    masked C a b i j≠0 ↔ C i j≠0 ∧ a i=b j := by
  rw [entry];cases h:a i <;> cases h':b j <;> simp [sign]
private lemma mono {m n : ℕ} (C : Rect m n) (b i) (hi : i∉mixedRows C b) (j l)
    (hj : C i j≠0) (hl : C i l≠0) : b j=b l := by
  classical
  by_contra hh
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,l,hj,hl,hh⟩)
private lemma killed {m n : ℕ} (C : Rect m n) (b i) (h : i∉mixedRows C b) (f) (j) :
    masked C (rowSigns C b f) b i j=0 := by
  by_contra hn
  obtain ⟨hj,hb⟩ := (survives ..).mp hn
  by_cases ht : b j=true
  · have hh : ∃ l,C i l≠0 ∧ b l=true := ⟨j,hj,ht⟩
    simp [rowSigns,h,hh,ht] at hb
  · have hh : ¬∃ l,C i l≠0 ∧ b l=true := by
      rintro ⟨l,hl,hh⟩;exact ht ((mono C b i h j l hj hl).trans hh)
    simp [rowSigns,h,hh,Bool.eq_false_iff.mpr ht] at hb

private lemma singleton_compare {m n : ℕ} (C : Rect m n) (a b i j) (hi : i∉mixedRows C b)
    (h : masked C a b i j≠0) : 0<cost C (.inl i) ∧ cost C (.inl i) ≤ op (masked C a b) := by
  classical
  let D := masked C a b
  let R := masked C (fun t => decide (t=i)) (fun _ => true)
  let P : Rect m m := Matrix.diagonal (Pi.single i 1)
  have hr (t l) : R t l=if t=i then 2*C t l else 0 := by
    rw [show R t l=(sign (decide (t=i))+sign true)*C t l from entry ..]
    by_cases hh:t=i <;> norm_num [hh,sign]
  have he : R=(sign (a i)) • (P*D) := by
    ext t l
    change R t l=sign (a i)*(P*D) t l
    rw [hr,Matrix.diagonal_mul]
    by_cases ht:t=i
    · subst t
      by_cases hl:C i l=0
      · simp [D,entry,hl]
      · obtain ⟨hj,hab⟩ := (survives ..).mp h
        have hb := (mono C b i hi j l hj hl).symm.trans hab.symm
        cases ha:a i <;> norm_num [D,entry,hb,ha,sign] <;> ring
    · simp [ht]
  change 0<‖R‖ ∧ ‖R‖ ≤ ‖D‖
  constructor
  · apply norm_pos_iff.mpr
    intro hz
    have hh : R i j=0 := congrArg (fun M : Rect m n => M i j) hz
    rw [hr,if_pos rfl] at hh
    exact (survives C a b i j).mp h |>.1 (by linarith)
  · rw [he,norm_smul,Real.norm_eq_abs,show |sign (a i)|=1 by cases a i <;> norm_num [sign],one_mul]
    have hp : ‖P‖=1 := by rw [show P=Matrix.diagonal (Pi.single i 1) from rfl,Matrix.l2_opNorm_diagonal,Pi.norm_single,norm_one]
    simpa [hp] using Matrix.l2_opNorm_mul P D

private lemma search_exact {m n : ℕ} (C : Rect m n) {r : ℝ} :
    IsLeast (values C) r ↔ IsLeast (prices C) r := by
  classical
  have sub : prices C⊆values C := by
    rintro v ⟨hv,⟨i|⟨b,f⟩,rfl⟩⟩
    · exact ⟨hv,_,_,rfl⟩
    · exact ⟨hv,_,_,rfl⟩
  have dom {v : ℝ} (hv : v∈values C) : ∃ w∈prices C,w ≤ v := by
    rcases hv with ⟨hp,a,b,rfl⟩
    by_cases h : ∃ i j,i∉mixedRows C b ∧ masked C a b i j≠0
    · obtain ⟨i,j,hi,hj⟩ := h
      obtain ⟨h1,h2⟩ := singleton_compare C a b i j hi hj
      exact ⟨_,⟨h1,.inl i,rfl⟩,h2⟩
    · let f : mixedRows C b→Bool := fun i => a i
      have heq : masked C (rowSigns C b f) b=masked C a b := by
        ext i j
        by_cases hi:i∈mixedRows C b
        · simp only [entry,rowSigns,hi,dif_pos,f]
        · rw [killed C b i hi];by_contra h';exact h ⟨i,j,hi,Ne.symm h'⟩
      exact ⟨_,⟨hp,.inr ⟨b,f⟩,congrArg op heq⟩,le_rfl⟩
  constructor
  · rintro ⟨hm,hl⟩
    obtain ⟨w,hw,hle⟩ := dom hm
    exact ⟨le_antisymm hle (hl (sub hw)) ▸ hw,fun _ h => hl (sub h)⟩
  · rintro ⟨hm,hl⟩
    refine ⟨sub hm,?_⟩
    intro t ht;obtain ⟨w,hw,hwt⟩ := dom ht;exact (hl hw).trans hwt
end OMA.S_mo_242409
namespace OMA.S_mo_242409
open Matrix Finset
open scoped Matrix.Norms.L2Operator
private lemma col_sq {m n : ℕ} (D : Rect m n) (j : Fin n) : ∑ i,(D i j)^2 ≤ op D^2 := by
  let v := EuclideanSpace.basisFun (Fin n) ℝ j
  have h := D.toEuclideanLin.toContinuousLinearMap.le_opNorm v
  change ‖D.toEuclideanLin v‖ ≤ op D*‖v‖ at h
  rw [show ‖v‖=1 from (EuclideanSpace.basisFun _ ℝ).norm_eq_one _,mul_one] at h
  have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h
  rw [EuclideanSpace.real_norm_sq_eq] at hh
  simpa [op,v,EuclideanSpace.basisFun_apply,Matrix.toLpLin_apply] using hh
private lemma row_sq {m n : ℕ} (D : Rect m n) (i : Fin m) : ∑ j,(D i j)^2 ≤ op D^2 := by
  have h := col_sq Dᴴ i
  change _ ≤ ‖Dᴴ‖^2 at h
  rw [Matrix.l2_opNorm_conjTranspose] at h
  change _ ≤ ‖D‖^2
  simpa using h

private lemma at_most_one {k : ℕ} (d : Fin k→ℝ) (hu : ∀ i,d i≠0 → (d i)^2=4)
    (hb : ∑ i,(d i)^2 < 8) (i j : Fin k) (hi : d i≠0) (hj : d j≠0) : i=j := by
  by_contra hh
  have h := sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ) (f:=fun z => (d z)^2) (subset_univ _) (by intros;positivity)
  rw [sum_pair hh,hu i hi,hu j hj] at h;linarith

private lemma norm_partial {m n : ℕ} (D : Rect m n) (hu : ∀ i j,D i j≠0 → (D i j)^2=4)
    (hr : ∀ i j l,D i j≠0 → D i l≠0 → j=l)
    (hc : ∀ i t j,D i j≠0 → D t j≠0 → i=t) : op D ≤ 2 := by
  let v : Fin n→ℝ := fun j => ∑ i,(D i j)^2
  have hgram : Dᴴ*D=Matrix.diagonal v := by
    ext j l
    by_cases h:j=l
    · subst l;simp [Matrix.mul_apply,v,pow_two]
    · rw [Matrix.diagonal_apply_ne _ h,Matrix.mul_apply]
      apply sum_eq_zero
      intro i _
      by_cases hh:D i j=0
      · simp [hh]
      · have : D i l=0 := by by_contra hz;exact h (hr i j l hh hz)
        simp [this]
  have hV (j : Fin n) : |v j| ≤ 4 := by
    have hp : 0 ≤ v j := sum_nonneg fun i _ => sq_nonneg _
    rw [abs_of_nonneg hp]
    by_cases h : ∃i,D i j≠0
    · obtain ⟨i,hi⟩ := h
      change (∑ t,(D t j)^2) ≤ 4
      rw [sum_eq_single i,hu i j hi]
      · intro t _ ht
        have : D t j=0 := by by_contra hz;exact ht (hc t i j hz hi)
        simp [this]
      · simp
    · have hz (i : Fin m) : D i j=0 := by by_contra hh;exact h ⟨i,hh⟩
      simp [v,hz]
  have hOp := Matrix.l2_opNorm_conjTranspose_mul_self D
  rw [hgram,Matrix.l2_opNorm_diagonal] at hOp
  have hv : ‖v‖ ≤ 4 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun j => hV j)
  change ‖D‖ ≤ 2
  nlinarith only [hv,hOp,norm_nonneg D]

private lemma signed_sq {m n : ℕ} (C : Rect m n) (hu : ∀ i j,C i j≠0 → |C i j|=1) (a b) (i j)
    (h : masked C a b i j≠0) : (masked C a b i j)^2=4 := by
  obtain ⟨hC,hab⟩ := (survives ..).mp h
  have hh : (C i j)^2=1 := by rw [←sq_abs,hu i j hC];norm_num
  rw [entry,←hab,mul_pow,hh]
  cases a i <;> norm_num [sign]

private lemma two_lower {m n : ℕ} {C : Rect m n} (hu : ∀ i j,C i j≠0 → |C i j|=1) :
    2∈lowerBounds (values C) := by
  rintro v ⟨hv,a,b,rfl⟩
  let D := masked C a b
  have hne : D≠0 := by
    intro h;change 0<‖D‖ at hv;rw [h,norm_zero] at hv;linarith
  obtain ⟨i,j,h⟩ : ∃i j,D i j≠0 := by
    by_contra! hh
    exact hne (Matrix.ext hh)
  have he := signed_sq C hu a b i j h
  have hentry := (single_le_sum (f:=fun i => (D i j)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (col_sq D j)
  change (D i j)^2=4 at he
  change 2 ≤ ‖D‖
  change _ ≤ ‖D‖^2 at hentry
  nlinarith only [he,hentry,norm_nonneg D]

private lemma matching_test {m n : ℕ} (C : Rect m n) (hu : ∀ i j,C i j≠0 → |C i j|=1) :
    IsLeast (values C) 2 ↔ matchingCut C := by
  have flip (a : Fin m→Bool) (b : Fin n→Bool) (i j) :
      masked C a (fun j => !(b j)) i j≠0 ↔ crosses C a b i j := by
    rw [survives,crosses];cases a i <;> cases b j <;> simp
  constructor
  · rintro ⟨⟨_,a,b,hv⟩,_⟩
    let D := masked C a b
    have hf (i j) : crosses C a (fun j => !(b j)) i j ↔ D i j≠0 := by simpa [D] using (flip a (fun j => !(b j)) i j).symm
    change op D=2 at hv
    have hne : D≠0 := by
      intro hh;change ‖D‖=2 at hv;rw [hh,norm_zero] at hv;norm_num at hv
    refine ⟨a,fun j => !(b j),?_,?_,?_⟩
    · by_contra! h;exact hne (Matrix.ext (fun i j => by by_contra hz;exact h i j ((hf i j).mpr hz)))
    · intro i j l hj hl
      apply at_most_one (D i) (signed_sq C hu a b i) _ j l ((hf ..).mp hj) ((hf ..).mp hl)
      have hh := row_sq D i;rw [hv] at hh;linarith
    · intro i t j hi ht
      apply at_most_one (fun i => D i j) (fun i => signed_sq C hu a b i j) _ i t ((hf ..).mp hi) ((hf ..).mp ht)
      have hh := col_sq D j;rw [hv] at hh;linarith
  · rintro ⟨a,b,⟨i,j,hij⟩,hr,hc⟩
    let D := masked C a (fun j => !(b j))
    have hn : D≠0 := by
      intro hh
      exact (flip a b i j).mpr hij (congrArg (fun M : Rect m n => M i j) hh)
    have hmem : op D∈values C := ⟨show 0<‖D‖ from norm_pos_iff.mpr hn,a,_,rfl⟩
    have hle := norm_partial D (signed_sq C hu a _) (fun i j l h h' => hr i j l ((flip ..).mp h) ((flip ..).mp h'))
       (fun i t j h h' => hc i t j ((flip ..).mp h) ((flip ..).mp h'))
    exact ⟨le_antisymm hle (two_lower hu hmem) ▸ hmem,two_lower hu⟩
private lemma gap {m n : ℕ} (C : Rect m n) (hu : ∀ i j,C i j≠0 → |C i j|=1) :
    ∀ r∈values C,r=2 ∨ 2*Real.sqrt 2 ≤ r := by
  rintro _ ⟨hv,a,b,rfl⟩
  let D := masked C a b
  by_cases h : 2*Real.sqrt 2 ≤ op D
  · exact Or.inr h
  left
  have hsq : op D^2<8 := by
    have hh := (sq_lt_sq₀ hv.le (by positivity : 0 ≤ 2*Real.sqrt 2)).2 (lt_of_not_ge h)
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at hh
    norm_num at hh
    exact hh
  apply le_antisymm _ (two_lower hu ⟨hv,a,b,rfl⟩)
  exact norm_partial D (signed_sq C hu a b)
    (fun i => at_most_one (D i) (signed_sq C hu a b i) ((row_sq D i).trans_lt hsq))
    (fun i t j => at_most_one (fun k => D k j) (fun k => signed_sq C hu a b k j) ((col_sq D j).trans_lt hsq) i t)
end OMA.S_mo_242409
namespace OMA.S_mo_242409
private def edgeB (i : Fin 8) (j : Fin 4) : Bool := decide (exampleInt i j≠0)
private lemma edge_yes (i : Fin 8) (j : Fin 4) : edgeB i j=true ↔ exampleInt i j≠0 := by simp [edgeB]
private lemma example_least : IsLeast (values exampleMatrix) 2 := by
  apply (matching_test _ ?_).mpr
  · let a : Fin 8→Bool := ![false,true,false,true,true,false,true,false]
    let b : Fin 4→Bool := ![true,false,true,false]
    have he (i j) : crosses exampleMatrix a b i j ↔ edgeB i j=true ∧ a i≠b j := by simp [crosses,exampleMatrix,edgeB]
    refine ⟨a,b,?_,?_,?_⟩ <;> simp only [he] <;> decide
  · have h : ∀ (i : Fin 8) (j : Fin 4),exampleInt i j=0 ∨ exampleInt i j=1 ∨ exampleInt i j= -1 := by intro i j;fin_cases i <;> fin_cases j <;> decide
    intro i j;rcases h i j with hh|hh|hh <;> simp [exampleMatrix,hh]

private lemma trial_count {m n : ℕ} (C : Rect m n) :
    Fintype.card (Plan C)=m+∑ b : Fin n→Bool,2^(mixedRows C b).card := by
  classical
  simp [Plan,Fintype.card_sigma]
private lemma example_count : Fintype.card (Plan exampleMatrix)=714 := by
  rw [trial_count]
  let F (b : Fin 4→Bool) := Finset.univ.filter (fun i : Fin 8 => ∃ (j l : Fin 4),edgeB i j=true ∧ edgeB i l=true ∧ b j≠b l)
  have hh (b : Fin 4→Bool) : mixedRows exampleMatrix b=F b := by
    classical
    ext i;simp [F,mixedRows,exampleMatrix,edgeB]
  simp_rw [hh]
  decide
end OMA.S_mo_242409
namespace OMA.S_mo_242409
open Matrix Finset
open scoped Matrix.Norms.L2Operator
private lemma attained {m n : ℕ} (C : Rect m n) (h : C≠0) :
    ∃ r, IsLeast (values C) r ∧ IsLeast (prices C) r := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j,C i j≠0 := by by_contra! hh;exact h (Matrix.ext hh)
  let R := masked C (fun t => decide (t=i)) (fun _ => true)
  have hR : R≠0 := by
    intro hz
    have hc : R i j≠0 := (survives ..).mpr ⟨hij,by simp⟩
    exact hc (congrArg (fun M : Rect m n => M i j) hz)
  let F := (Finset.univ.image (cost C)).filter (fun r => 0<r)
  have he : (↑F : Set ℝ)=prices C := by ext x;simp [F,prices,and_comm]
  have hn : F.Nonempty := by
    refine ⟨cost C (.inl i),mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩⟩
    exact (show 0<‖R‖ from norm_pos_iff.mpr hR)
  have hl := F.isLeast_min' hn
  rw [he] at hl
  exact ⟨_,(search_exact C).mpr hl,hl⟩
end OMA.S_mo_242409
namespace OMA.S_mo_242409
private theorem solution : type_of% @main := by
  refine ⟨?_,example_least,example_count⟩
  intro m n C
  exact ⟨fun _ => search_exact C,attained C,trial_count C,fun h => ⟨matching_test C h,gap C h⟩⟩
end OMA.S_mo_242409
theorem OMA.solution : type_of% @OMA.S_mo_242409.main := OMA.S_mo_242409.solution
