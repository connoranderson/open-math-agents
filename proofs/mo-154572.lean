import OMAStatements.S_mo_154572

namespace OMA.S_mo_154572

variable {X V Z : Type} [Fintype X] [Fintype V] [Fintype Z]

lemma lp_iff (P : X → V → ℝ) (ε : ℝ) (K : X → Z → ℝ) :
    (∃ h, FeasibleLP P ε K h) ↔ Channel K ∧ leakage P K ≤ ε := by
  constructor
  · rintro ⟨h, hK, hh, hs⟩
    refine ⟨hK,?_⟩
    have hb : (∑ z, ∑ v, |dv P K v z|) ≤ ∑ z, ∑ v, h v z := by
      gcongr with z _ v _
      exact abs_le.mpr ⟨by linarith [(hh v z).2],(hh v z).1⟩
    dsimp [leakage]
    linarith
  · rintro ⟨hK,hl⟩
    refine ⟨fun v z => |dv P K v z|,hK,fun v z => ⟨le_abs_self _,neg_le_abs _⟩,?_⟩
    unfold leakage at hl
    linarith

variable [DecidableEq X]

lemma score_le (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Finset X) :
    score P K s ≤ utility P K := by
  unfold score utility
  gcongr with z _ x _
  split_ifs <;> simp [le_abs_self,neg_le_abs]

noncomputable def positiveSet (P : X → V → ℝ) (K : X → Z → ℝ) (z : Z) : Finset X :=
  Finset.univ.filter (fun x => 0 ≤ dx P K x z)

lemma score_eq (P : X → V → ℝ) (K : X → Z → ℝ) :
    score P K (positiveSet P K) = utility P K := by
  unfold score utility
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : 0 ≤ dx P K x z
  · simp [positiveSet,hx,abs_of_nonneg hx]
  · simp [positiveSet,hx,abs_of_neg (lt_of_not_ge hx)]

end OMA.S_mo_154572

namespace OMA.S_mo_154572

open Set Finset

lemma fixed_attains {X V Z : Type} [Fintype X] [Fintype V] [Fintype Z] [Nonempty Z]
    (P : X → V → ℝ) (hP : Joint P) (ε : ℝ) (hε : 0<ε) :
    ∃ m, IsGreatest (values P ε Z) m := by
  classical
  let F : Set (X → Z → ℝ) := {K | Channel K ∧ leakage P K ≤ ε}
  have hU : Continuous (utility P : (X → Z → ℝ) → ℝ) := by
    unfold utility dx pz; fun_prop
  have hL : Continuous (leakage P : (X → Z → ℝ) → ℝ) := by
    unfold leakage dv pz; fun_prop
  have hC : IsClosed {K : X → Z → ℝ | Channel K} := by
    change IsClosed ({K : X → Z → ℝ | ∀ x z, 0 ≤ K x z} ∩ {K | ∀ x, ∑ z,K x z=1})
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_le continuous_const (by fun_prop)))).inter (isClosed_iInter (fun _ =>
      isClosed_eq (by fun_prop) continuous_const))
  have hcl : IsClosed F := hC.inter (isClosed_le hL continuous_const)
  have hcpt : IsCompact F := by
    apply (isCompact_Icc (a := (0 : X → Z → ℝ)) (b := 1)).of_isClosed_subset hcl
    intro K hK
    refine ⟨hK.1.1,fun x z => ?_⟩
    exact (Finset.single_le_sum (fun j _ => hK.1.1 x j) (mem_univ z)).trans_eq (hK.1.2 x)
  let o : Z := Classical.choice inferInstance
  let K₀ (_ : X) (z : Z) : ℝ := if z=o then 1 else 0
  have hz (z : Z) : pz P K₀ z=if z=o then 1 else 0 := by
    by_cases h : z=o <;> simp [pz,K₀,h,px,hP.2]
  have hzero : leakage P K₀=0 := by
    have hd (v : V) (z : Z) : dv P K₀ v z=0 := by
      rw [dv,hz]
      by_cases h : z=o <;> simp [K₀,h,pv]
    simp [leakage,hd]
  have hne : F.Nonempty := by
    refine ⟨K₀,⟨⟨fun x z => ?_,fun x => ?_⟩,hzero ▸ hε.le⟩⟩
    · dsimp [K₀]; split <;> norm_num
    · simp [K₀]
  obtain ⟨K,hK,hmax⟩ := hcpt.exists_isMaxOn hne hU.continuousOn
  refine ⟨utility P K,⟨⟨K,hK.1,hK.2,rfl⟩,?_⟩⟩
  rintro t ⟨K',h₁,h₂,rfl⟩
  exact hmax ⟨h₁,h₂⟩

end OMA.S_mo_154572

namespace OMA.S_mo_154572

open Finset
variable {X V Z Y : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [DecidableEq Y]

noncomputable def regroup (s : Z → Y) (f : Z → ℝ) (y : Y) : ℝ :=
  ∑ z ∈ univ.filter (fun z => s z = y), f z

lemma regroup_total (s : Z → Y) (f : Z → ℝ) : ∑ y, regroup s f y = ∑ z, f z := by
  simp only [regroup, sum_filter]
  rw [sum_comm]
  simp

omit [Fintype Y] in
lemma regroup_sum {I : Type} [Fintype I] (s : Z → Y) (f : I → Z → ℝ) (y : Y) :
    regroup s (fun z => ∑ i, f i z) y = ∑ i, regroup s (f i) y := by
  unfold regroup
  rw [sum_comm]

omit [Fintype Y] in
lemma regroup_mul (s : Z → Y) (a : ℝ) (f : Z → ℝ) (y : Y) :
    regroup s (fun z => a * f z) y = a * regroup s f y := by simp [regroup,mul_sum]

omit [Fintype Y] in
lemma regroup_sub (s : Z → Y) (f g : Z → ℝ) (y : Y) :
    regroup s (fun z => f z - g z) y = regroup s f y - regroup s g y := by
  simp [regroup,sum_sub_distrib]

omit [Fintype Y] in
lemma regroup_label (s : Z → Y) (g : Y → ℝ) (f : Z → ℝ) (y : Y) :
    g y * regroup s f y = regroup s (fun z => g (s z)*f z) y := by
  unfold regroup
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  simp only [(mem_filter.mp hz).2]

noncomputable def coarse (s : Z → Y) (K : X → Z → ℝ) (x : X) : Y → ℝ := regroup s (K x)

omit [Fintype X] in
lemma channel_coarse (s : Z → Y) (K : X → Z → ℝ) (hc : Channel K) : Channel (coarse s K) := by
  refine ⟨fun x y => sum_nonneg (fun z _ => hc.1 x z),fun x => ?_⟩
  exact (regroup_total s (K x)).trans (hc.2 x)

omit [Fintype Y] in
lemma pz_coarse (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Y) (y : Y) :
    pz P (coarse s K) y = regroup s (pz P K) y := by
  change (∑ x, px P x * regroup s (K x) y) = regroup s (fun z => ∑ x, px P x * K x z) y
  simp [regroup_sum,regroup_mul]

omit [Fintype Y] in
lemma dx_coarse (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Y) (x : X) (y : Y) :
    dx P (coarse s K) x y = regroup s (dx P K x) y := by
  change px P x * (regroup s (K x) y - pz P (coarse s K) y) = regroup s (fun z => px P x * (K x z - pz P K z)) y
  simp [pz_coarse,regroup_mul,regroup_sub]

omit [Fintype Y] in
lemma dv_coarse (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Y) (v : V) (y : Y) :
    dv P (coarse s K) v y = regroup s (dv P K v) y := by
  change (∑ x, P x v * regroup s (K x) y) - pv P v * pz P (coarse s K) y = regroup s (fun z => (∑ x, P x v * K x z) - pv P v * pz P K z) y
  simp [pz_coarse,regroup_sum,regroup_mul,regroup_sub]

lemma double_total {I : Type} [Fintype I] (s : Z → Y) (f : I → Z → ℝ) :
    ∑ y, ∑ i, regroup s (f i) y = ∑ z, ∑ i, f i z := by
  rw [sum_comm]
  simp_rw [regroup_total]
  rw [sum_comm]

lemma leakage_coarse (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Y) :
    leakage P (coarse s K) ≤ leakage P K := by
  unfold leakage
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← double_total s (fun v z => |dv P K v z|)]
  gcongr with y hy v hv
  rw [dv_coarse]
  exact Finset.abs_sum_le_sum_abs _ _

lemma score_coarse [DecidableEq X] (P : X → V → ℝ) (K : X → Z → ℝ) (s : Z → Finset X) :
    score P (coarse s K) id = score P K s := by
  unfold score
  congr 1
  rw [← double_total s (fun x z => (if x ∈ s z then 1 else -1)*dx P K x z)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [dx_coarse]
  exact regroup_label s (fun t => if x ∈ t then 1 else -1) (dx P K x) y

lemma compress [DecidableEq X] (P : X → V → ℝ) (K : X → Z → ℝ) (hc : Channel K) :
    ∃ L : X → Finset X → ℝ, Channel L ∧ leakage P L ≤ leakage P K ∧
      score P L id = utility P K := by
  let s := positiveSet P K
  exact ⟨coarse s K,channel_coarse _ _ hc,leakage_coarse _ _ _,(score_coarse P K s).trans (score_eq _ _)⟩

end OMA.S_mo_154572

namespace OMA.S_mo_154572

theorem submission : ∀ {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] (P : X → V → ℝ),
    Joint P → ∀ ε : ℝ, 0<ε →
    (∀ (Z : Type) [Fintype Z] [Nonempty Z], ∃ m : ℝ,
      IsGreatest (values P ε Z) m ∧ IsGreatest (⋃ s : Z → Finset X, lpValues P ε s) m) ∧
    (∃ m : ℝ, IsGreatest (allValues P ε) m ∧ IsGreatest (lpValues P ε (id : Finset X → Finset X)) m) := by
  intro X V _ _ _ P hP ε hε
  constructor
  · intro Z _ _
    obtain ⟨m,hm⟩ := fixed_attains (Z:=Z) P hP ε hε
    refine ⟨m,hm,?_,?_⟩
    · obtain ⟨K,hc,hl,he⟩ := hm.1
      obtain ⟨h,hh⟩ := (lp_iff P ε K).2 ⟨hc,hl⟩
      exact Set.mem_iUnion.mpr ⟨positiveSet P K,K,h,hh,(score_eq P K).trans he⟩
    · intro t ht
      obtain ⟨s,K,h,hh,rfl⟩ := Set.mem_iUnion.mp ht
      obtain ⟨hc,hl⟩ := (lp_iff P ε K).1 ⟨h,hh⟩
      exact (score_le P K s).trans (hm.2 ⟨K,hc,hl,rfl⟩)
  · obtain ⟨m,hm⟩ := fixed_attains (Z:=Finset X) P hP ε hε
    obtain ⟨K,hc,hl,he⟩ := hm.1
    refine ⟨m,⟨⟨Finset X,inferInstance,hm.1⟩,?_⟩,?_,?_⟩
    · rintro t ⟨Z,fZ,ht⟩
      let := fZ
      obtain ⟨J,hJ,hεJ,rfl⟩ := ht
      obtain ⟨L,hL,hεL,hscore⟩ := compress P J hJ
      exact hscore ▸ (score_le P L id).trans (hm.2 ⟨L,hL,hεL.trans hεJ,rfl⟩)
    · obtain ⟨L,hL,hεL,hscore⟩ := compress P K hc
      obtain ⟨h,hh⟩ := (lp_iff P ε L).2 ⟨hL,hεL.trans hl⟩
      exact ⟨L,h,hh,hscore.trans he⟩
    · rintro t ⟨J,h,hh,rfl⟩
      obtain ⟨hJ,hεJ⟩ := (lp_iff P ε J).1 ⟨h,hh⟩
      exact (score_le P J id).trans (hm.2 ⟨J,hJ,hεJ,rfl⟩)

end OMA.S_mo_154572


theorem OMA.solution : type_of% @OMA.S_mo_154572.main := @OMA.S_mo_154572.submission
