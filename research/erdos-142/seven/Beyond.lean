import Seven

/-!
# Seven-term extremal values beyond Shao et al.'s Table 4

The last value in Shao, Deng, Liang and Xu, Table 4, is r₇(148)=110.
The hypotheses below list the earlier finite upper bounds used in the
deduction. All lower bounds, the partition inequality and the interpolation
between endpoints are kernel-checked.
-/

namespace Erdos142Seven
open Finset

private theorem r_mono {a b : ℕ} (h : a≤b) : r 7 a ≤ r 7 b := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨s,hs,hf,rfl⟩
  refine le_csSup ?_ ⟨s,hs.trans (Icc_subset_Icc_right h),hf,rfl⟩
  refine ⟨(Icc 1 b : Finset ℕ).card,?_⟩
  rintro _ ⟨v,hv,_,rfl⟩
  exact card_le_card hv

private theorem size_bound (n : ℕ) : r 7 n ≤ n := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨s,hs,_,rfl⟩
  simpa using card_le_card hs

private theorem growth {a b : ℕ} (h : a≤b) : r 7 b ≤ r 7 a+(b-a) := by
  have hs := subadditive 7 a (b-a) (by decide)
  rw [Nat.add_sub_of_le h] at hs
  exact hs.trans (Nat.add_le_add_left (size_bound _) _)

/-- On an interval where two extremal bounds force a gain of one per step,
every intermediate value is determined. -/
private theorem rising {a b n u v : ℕ} (ha : r 7 a ≤ u) (hb : v ≤ r 7 b)
    (han : a≤n) (hnb : n≤b) (h : u+(b-a)=v) : r 7 n = u+(n-a) := by
  have h₁ := growth han
  have h₂ := growth hnb
  omega

private theorem flat {a b n v : ℕ} (ha : v ≤ r 7 a) (hb : r 7 b ≤ v)
    (han : a≤n) (hnb : n≤b) : r 7 n = v :=
  le_antisymm ((r_mono hnb).trans hb) (ha.trans (r_mono han))

private theorem add_ub {a b u v : ℕ} (ha : r 7 a≤u) (hb : r 7 b≤v) :
    r 7 (a+b) ≤ u+v := (subadditive 7 a b (by decide)).trans (Nat.add_le_add ha hb)

set_option maxRecDepth 6000 in
private theorem low174 : 132 ≤ r 7 174 :=
  numeric_lower 174 47513395038235469197681199456243424280989349059739518 132 (by decide) (by decide)

set_option maxRecDepth 6000 in
private theorem low181 : 138 ≤ r 7 181 :=
  numeric_lower 181 6081714587197672848983672618860585834779774642657673086 138 (by decide) (by decide)

set_option maxRecDepth 6000 in
private theorem low216 : 162 ≤ r 7 216 :=
  numeric_lower 216 208966023186643030241297965204373816489278376414764449676679692158 162 (by decide) (by decide)

set_option maxRecDepth 6000 in
private theorem low223 : 168 ≤ r 7 223 :=
  numeric_lower 223 26747663523663054078116640941489322760850842417353140485763046031230 168 (by decide) (by decide)

set_option maxRecDepth 6000 in
private theorem low230 : 174 ≤ r 7 230 :=
  numeric_lower 230 3423700943584643668206160541905962787639131039657465273104817937432446 174 (by decide) (by decide)

set_option maxRecDepth 6000 in
private theorem low237 : 180 ≤ r 7 237 :=
  numeric_lower 237 438233720791390162276595779865358566292058996286391818248343844036788094 180 (by decide) (by decide)

set_option maxRecDepth 6000 in
private theorem low286 : 216 ≤ r 7 286 :=
  numeric_lower 286 246703652707161340032334139324279072428895944514291408465902019058195429411450263682942 216 (by decide) (by decide)

set_option maxHeartbeats 2000000 in
/-- Nine smaller bounds give forty exact values beyond the published
endpoint 148. Every number on each asserted interval is quantified. -/
theorem beyond_table
    (u45 : r 7 45 ≤ 36) (u62 : r 7 62 ≤ 48) (u66 : r 7 66 ≤ 51)
    (u70 : r 7 70 ≤ 54) (u94 : r 7 94 ≤ 72) (u108 : r 7 108 ≤ 81)
    (u112 : r 7 112 ≤ 84) (u119 : r 7 119 ≤ 90) (u145 : r 7 145 ≤ 108) :
    r 7 174 = 132 ∧
    (∀ n, 178≤n → n≤181 → r 7 n=135+(n-178)) ∧
    (∀ n, 182≤n → n≤188 → r 7 n=138+(n-182)) ∧
    (∀ n, 188≤n → n≤190 → r 7 n=144) ∧
    r 7 216 = 162 ∧
    (∀ n, 220≤n → n≤223 → r 7 n=165+(n-220)) ∧
    (∀ n, 224≤n → n≤230 → r 7 n=168+(n-224)) ∧
    (∀ n, 231≤n → n≤237 → r 7 n=174+(n-231)) ∧
    (∀ n, 237≤n → n≤239 → r 7 n=180) ∧
    (∀ n, 286≤n → n≤290 → r 7 n=216) := by
  have ub174 : r 7 174≤132 := add_ub u62 u112
  have ub178 : r 7 178≤135 := add_ub u66 u112
  have ub182 : r 7 182≤138 := add_ub u70 u112
  have ub190 : r 7 190≤144 := add_ub u45 u145
  have ub216 : r 7 216≤162 := add_ub u108 u108
  have ub220 : r 7 220≤165 := add_ub u108 u112
  have ub224 : r 7 224≤168 := add_ub u112 u112
  have ub231 : r 7 231≤174 := add_ub u112 u119
  have ub239 : r 7 239≤180 := add_ub u94 u145
  have ub290 : r 7 290≤216 := add_ub u145 u145
  exact ⟨le_antisymm ub174 low174,
    fun _ a b => rising ub178 low181 a b rfl,
    fun _ a b => rising ub182 lower188 a b rfl,
    fun _ a b => flat lower188 ub190 a b,
    le_antisymm ub216 low216,
    fun _ a b => rising ub220 low223 a b rfl,
    fun _ a b => rising ub224 low230 a b rfl,
    fun _ a b => rising ub231 low237 a b rfl,
    fun _ a b => flat low237 ub239 a b,
    fun _ a b => flat low286 ub290 a b⟩

set_option maxRecDepth 5000 in
theorem lower149 : 111 ≤ r 7 149 :=
  numeric_lower 149 1414864976797335505506280155746874897605588974 111 (by decide) (by decide)

theorem first_after_table (published : r 7 148 ≤ 110) : r 7 149 = 111 := by
  have h := growth (a:=148) (b:=149) (by decide)
  have hl := lower149
  omega

end Erdos142Seven

#print axioms Erdos142Seven.beyond_table
#print axioms Erdos142Seven.first_after_table
