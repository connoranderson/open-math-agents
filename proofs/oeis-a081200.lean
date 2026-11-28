import OMAStatements.S_oeis_a081200

/-!
# Collinear full-width sets in cubic grids

The coordinate-word classification generalizes George Pickett's (@grp06)
six-point proof in open-math-agents PR 13314 to all widths at least two.
The sixth binomial transform is then calculated from the parity sequence.
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/13314
https://oeis.org/A081200
-/

namespace OMA.S_oeis_a081200

variable {d : ℕ}
private abbrev Symbol (d : ℕ) := Fin (d+2) ⊕ Bool
private abbrev Word (d n : ℕ) := Fin n → Symbol d

private def value : Symbol d → Fin (d+2) → Fin (d+2)
  | .inl a, _ => a
  | .inr true, t => t
  | .inr false, t => t.rev

private def slope : Symbol d → ℤ
  | .inl _ => 0
  | .inr true => 1
  | .inr false => -1

private def point {n : ℕ} (w : Word d n) (t : Fin (d+2)) : Grid (d+2) n :=
  fun i => value (w i) t

private def active {n : ℕ} (w : Word d n) : Prop :=
  ∃ (i : Fin n) (b : Bool), w i = .inr b

private noncomputable def entries {n : ℕ} (w : Word d n) : Finset (Grid (d+2) n) := by
  classical
  exact Finset.univ.image (point w)

private theorem mem_entries {n : ℕ} {w : Word d n} {p : Grid (d+2) n} :
    p ∈ entries w ↔ ∃ t, point w t = p := by
  classical
  simp [entries]

private theorem cast_rev (t : Fin (d+2)) : (t.rev : ℤ) = ((d : ℤ)+1) - (t : ℤ) := by
  have ht := t.isLt
  simp only [Fin.val_rev]
  omega

private theorem value_affine (c : Symbol d) (t : Fin (d+2)) :
    (value c t : ℤ) = (value c 0 : ℤ) + (t : ℤ) * slope c := by
  rcases c with a | (_ | _)
  · simp [value, slope]
  · change (t.rev : ℤ) = ((0 : Fin (d+2)).rev : ℤ) + (t : ℤ) * (-1)
    rw [cast_rev t, cast_rev (0 : Fin (d+2))]
    change ((d : ℤ)+1) - (t : ℤ) = (((d : ℤ)+1) - 0) + (t : ℤ) * (-1)
    ring
  · simp [value, slope]

private theorem value_active_injective (b : Bool) : Function.Injective (value (d:=d) (.inr b)) := by
  cases b <;> simp [value, Function.Injective]

private theorem symbol_injective :
    Function.Injective (fun c : Symbol d => (value c 0, value c 1)) := by
  intro c e h
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
  rcases c with a | (_ | _) <;> rcases e with b | (_ | _)
  all_goals first | rfl | exact congrArg Sum.inl h₀ | skip
  all_goals
    have h0 := congrArg Fin.val h₀
    have h1 := congrArg Fin.val h₁
    simp only [value, Fin.val_rev, Fin.val_zero, Fin.val_one] at h0 h1
    omega

private theorem entries_valid {n : ℕ} {w : Word d n} (hw : active w) :
    (entries w).card = d+2 ∧ Collinear (entries w) := by
  classical
  obtain ⟨i, b, hi⟩ := hw
  have hp : Function.Injective (point w) := by
    intro u v h
    apply value_active_injective (d:=d) b
    simpa [point, hi] using congrFun h i
  constructor
  · simp [entries, Finset.card_image_of_injective _ hp]
  · refine ⟨point w 0, mem_entries.mpr ⟨0, rfl⟩, point w 1,
      mem_entries.mpr ⟨1, rfl⟩, fun h => (Fin.zero_ne_one : (0 : Fin (d+2)) ≠ 1) (hp h), ?_⟩
    intro z hz j k
    obtain ⟨t, rfl⟩ := mem_entries.mp hz
    change ((value (w j) t : ℤ) - value (w j) 0) *
        ((value (w k) 1 : ℤ) - value (w k) 0) =
      ((value (w k) t : ℤ) - value (w k) 0) *
        ((value (w j) 1 : ℤ) - value (w j) 0)
    rw [value_affine (w j) t, value_affine (w k) t,
      value_affine (w j) 1, value_affine (w k) 1]
    ring

-- The values at the first two parameters and the last force the integral step to be 0 or ±1.
private theorem classify (a b c : Fin (d+2))
    (h : (c : ℤ) = (a : ℤ) + ((d : ℤ)+1) * ((b : ℤ) - (a : ℤ))) :
    ∃ u : Symbol d, ∀ t : Fin (d+2),
      (value u t : ℤ) = (a : ℤ) + (t : ℤ) * ((b : ℤ) - (a : ℤ)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  rcases lt_trichotomy (b : ℤ) (a : ℤ) with hlt | heq | hgt
  · refine ⟨.inr false, fun t => ?_⟩
    have hu : (a : ℤ) ≤ (d : ℤ)+1 := by omega
    have hc0 : 0 ≤ (c : ℤ) := by positivity
    have hstep : (d:ℤ)+1 ≤ ((d:ℤ)+1)*((a:ℤ)-b) := by nlinarith
    have hA : (a : ℤ) = (d:ℤ)+1 := by nlinarith
    have hB : (b : ℤ) = d := by nlinarith [mul_nonneg (show (0:ℤ) ≤ d by positivity) (show 0 ≤ (a:ℤ)-b-1 by omega)]
    rw [hA, hB, show value (.inr false) t = t.rev from rfl, cast_rev]
    ring
  · refine ⟨.inl a, fun t => ?_⟩
    simp [value, heq]
  · refine ⟨.inr true, fun t => ?_⟩
    have hu : (c : ℤ) ≤ (d : ℤ)+1 := by omega
    have hstep : (d:ℤ)+1 ≤ ((d:ℤ)+1)*((b:ℤ)-a) := by nlinarith
    have hA : (a : ℤ) = 0 := by nlinarith
    have hB : (b : ℤ) = 1 := by nlinarith [mul_nonneg (show (0:ℤ) ≤ d by positivity) (show 0 ≤ (b:ℤ)-a-1 by omega)]
    rw [hA, hB]
    change (t : ℤ) = 0 + (t : ℤ) * (1 - 0)
    ring

private theorem entries_surj {n : ℕ} {s : Finset (Grid (d+2) n)}
    (hs : s.card = d+2) (hl : Collinear s) :
    ∃ w : Word d n, active w ∧ entries w = s := by
  classical
  obtain ⟨a, _, b, _, hab, hline⟩ := hl
  have hsome : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨i, hi⟩ := hsome
  have hd : (b i : ℤ) - (a i : ℤ) ≠ 0 := by
    intro h
    apply hi
    exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp h).symm)
  have hproj : Set.InjOn (fun p : Grid (d+2) n => p i) (s : Set (Grid (d+2) n)) := by
    intro x hx y hy hxy
    funext j
    have he : (x i : ℤ) = (y i : ℤ) := congrArg (fun q : Fin (d+2) => (q : ℤ)) hxy
    have hm : ((x j : ℤ) - (y j : ℤ)) * ((b i : ℤ) - (a i : ℤ)) = 0 := by
      linear_combination hline x hx j i - hline y hy j i +
        ((b j : ℤ) - (a j : ℤ)) * he
    have hval := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hd)
    exact Fin.ext (by exact_mod_cast hval)
  have hfull : (s.image (fun p : Grid (d+2) n => p i)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [Finset.card_image_of_injOn hproj, hs])
  have hp (t : Fin (d+2)) : ∃ x ∈ s, x i = t := by
    apply Finset.mem_image.mp
    rw [hfull]
    exact Finset.mem_univ t
  obtain ⟨x₀, hx₀, hi₀⟩ := hp 0
  obtain ⟨x₁, hx₁, hi₁⟩ := hp 1
  obtain ⟨xLast, hxLast, hiLast⟩ := hp (Fin.last (d+1))
  have h₀ : (x₀ i : ℤ) = 0 := by
    simpa using congrArg (fun t : Fin (d+2) => (t : ℤ)) hi₀
  have h₁ : (x₁ i : ℤ) = 1 := by
    simpa using congrArg (fun t : Fin (d+2) => (t : ℤ)) hi₁
  have hLast : (xLast i : ℤ) = (d:ℤ)+1 := by
    simpa using congrArg (fun t : Fin (d+2) => (t : ℤ)) hiLast
  have haff (z : Grid (d+2) n) (hz : z ∈ s) (j : Fin n) :
      (z j : ℤ) = (x₀ j : ℤ) + (z i : ℤ) * ((x₁ j : ℤ) - (x₀ j : ℤ)) := by
    have h0 := hline x₀ hx₀ j i
    have h1 := hline x₁ hx₁ j i
    rw [h₀] at h0
    rw [h₁] at h1
    have hm : ((z j : ℤ) - ((x₀ j : ℤ) + (z i : ℤ) * ((x₁ j : ℤ) - (x₀ j : ℤ)))) *
        ((b i : ℤ) - (a i : ℤ)) = 0 := by
      linear_combination hline z hz j i - h0 - (z i : ℤ) * (h1 - h0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hd)
  have hc (j : Fin n) :
      ∃ u : Symbol d, ∀ t : Fin (d+2),
        (value u t : ℤ) = (x₀ j : ℤ) + (t : ℤ) * ((x₁ j : ℤ) - (x₀ j : ℤ)) :=
    classify _ _ _ (by simpa [hLast] using haff xLast hxLast j)
  choose w hw using hc
  have he (z : Grid (d+2) n) (hz : z ∈ s) : point w (z i) = z := by
    funext j
    exact Fin.ext (by exact_mod_cast (hw j (z i)).trans (haff z hz j).symm)
  refine ⟨w, ?_, ?_⟩
  · cases e : w i with
    | inl c =>
      have e₀ := congrFun (he x₀ hx₀) i
      have e₁ := congrFun (he x₁ hx₁) i
      simp [point, e, value, hi₀, hi₁] at e₀ e₁
      exact ((Fin.zero_ne_one : (0 : Fin (d+2)) ≠ 1) (e₀.symm.trans e₁)).elim
    | inr b => exact ⟨i, b, e⟩
  · ext z
    rw [mem_entries]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨y, hy, hiy⟩ := hp t
      have hyPoint : point w t = y := by simpa [hiy] using he y hy
      rwa [hyPoint]
    · intro hz
      exact ⟨z i, he z hz⟩

private def flip : Symbol d → Symbol d
  | .inl a => .inl a
  | .inr b => .inr (!b)

private def reverse {n : ℕ} (w : Word d n) : Word d n := fun i => flip (w i)

private theorem reverse_reverse {n : ℕ} (w : Word d n) : reverse (reverse w) = w := by
  funext i
  rcases h : w i with a | b <;> simp [reverse, flip, h]

private theorem reverse_point {n : ℕ} (w : Word d n) (t : Fin (d+2)) :
    point (reverse w) t = point w t.rev := by
  funext i
  rcases h : w i with a | (_ | _) <;> simp [point, reverse, flip, value, h]

private theorem entries_reverse {n : ℕ} (w : Word d n) : entries (reverse w) = entries w := by
  ext z
  simp only [mem_entries, reverse_point]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.rev, ht⟩, fun ⟨t, ht⟩ => ⟨t.rev, by simpa using ht⟩⟩

private theorem reverse_active {n : ℕ} {w : Word d n} (h : active w) : active (reverse w) := by
  obtain ⟨i, b, hb⟩ := h
  exact ⟨i, !b, by simp [reverse, flip, hb]⟩

private theorem reverse_ne {n : ℕ} {w : Word d n} (h : active w) : w ≠ reverse w := by
  obtain ⟨i, b, hb⟩ := h
  intro he
  have hi := congrFun he i
  cases b <;> simp [reverse, flip, hb] at hi

private theorem entries_fiber {n : ℕ} {w v : Word d n} (hw : active w)
    (hv : entries v = entries w) : v = w ∨ v = reverse w := by
  obtain ⟨i, b, hb⟩ := hw
  have h_aligned (u : Word d n) (hu : entries u = entries w) (hi : u i = .inr b) : u = w := by
    have hp (t : Fin (d+2)) : point u t = point w t := by
      have hm : point u t ∈ entries w := by
        rw [← hu]
        exact mem_entries.mpr ⟨t, rfl⟩
      obtain ⟨k, hk⟩ := mem_entries.mp hm
      have hkt : k = t := value_active_injective (d:=d) b (by simpa [point, hb, hi] using congrFun hk i)
      exact hkt ▸ hk.symm
    funext j
    exact symbol_injective (Prod.ext (congrFun (hp 0) j) (congrFun (hp 1) j))
  have hvar : ∃ c, v i = .inr c := by
    cases hi : v i with
    | inr c => exact ⟨c, rfl⟩
    | inl a =>
      have hp (t : Fin (d+2)) : value (.inr b) t = a := by
        have hm : point w t ∈ entries v := by
          rw [hv]
          exact mem_entries.mpr ⟨t, rfl⟩
        obtain ⟨k, hk⟩ := mem_entries.mp hm
        simpa [point, hb, hi, value] using (congrFun hk i).symm
      exact ((Fin.zero_ne_one : (0 : Fin (d+2)) ≠ 1)
        (value_active_injective (d:=d) b ((hp 0).trans (hp 1).symm))).elim
  obtain ⟨c, hc⟩ := hvar
  by_cases he : c = b
  · exact Or.inl (h_aligned v hv (by simpa [he] using hc))
  · right
    have hf : (!c) = b := by cases c <;> cases b <;> simp_all
    have hrev := h_aligned (reverse v) ((entries_reverse v).trans hv) (by
      change flip (v i) = .inr b
      rw [hc]
      exact congrArg Sum.inr hf)
    simpa only [reverse_reverse] using congrArg reverse hrev

private noncomputable def words (d n : ℕ) : Finset (Word d n) := by
  classical
  exact Finset.univ.filter active

private noncomputable def lines (d n : ℕ) : Finset (Finset (Grid (d+2) n)) := by
  classical
  exact Finset.univ.filter (fun s => s.card = d+2 ∧ Collinear s)

private theorem words_card (d n : ℕ) : (words d n).card = (d+4) ^ n - (d+2) ^ n := by
  classical
  let f : Grid (d+2) n → Word d n := fun a i => .inl (a i)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact Sum.inl.inj (congrFun h i)
  have hrest : (Finset.univ.filter (fun w : Word d n => ¬ active w)) =
      (Finset.univ : Finset (Grid (d+2) n)).image f := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hi (i : Fin n) : ∃ a : Fin (d+2), w i = .inl a := by
        cases e : w i with
        | inl a => exact ⟨a, rfl⟩
        | inr b => exact (h ⟨i, b, e⟩).elim
      choose a ha using hi
      exact ⟨a, funext fun i => (ha i).symm⟩
    · rintro ⟨a, rfl⟩ ⟨i, b, hb⟩
      cases hb
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Word d n)))
    (p := active)
  rw [hrest, Finset.card_image_of_injective _ hf] at h
  simpa [words, Fintype.card_pi_const] using (Nat.eq_sub_of_add_eq h)

private theorem twice_lines (d n : ℕ) : (words d n).card = (lines d n).card * 2 := by
  classical
  have hmap : ∀ w ∈ words d n, entries w ∈ lines d n := by
    intro w hw
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, entries_valid (Finset.mem_filter.mp hw).2⟩
  have htwo (s : Finset (Grid (d+2) n)) (hs : s ∈ lines d n) :
      ((words d n).filter fun w => entries w = s).card = 2 := by
    have hls := (Finset.mem_filter.mp hs).2
    obtain ⟨w, hw, he⟩ := entries_surj hls.1 hls.2
    have hpair : ((words d n).filter fun v => entries v = s) = {w, reverse w} := by
      ext v
      simp only [Finset.mem_filter, words, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hv⟩
        exact entries_fiber hw (hv.trans he.symm)
      · rintro (rfl | rfl)
        · exact ⟨hw, he⟩
        · exact ⟨reverse_active hw, (entries_reverse w).trans he⟩
    rw [hpair]
    exact Finset.card_pair_eq_two_iff.mpr (reverse_ne hw)
  rw [Finset.card_eq_sum_card_fiberwise (f := entries) (t := lines d n) hmap]
  calc
    _ = ∑ s ∈ lines d n, (2 : ℕ) := Finset.sum_congr rfl htwo
    _ = _ := by simp

private theorem binomial_power (z : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k : ℤ)*z^k) = (z+1)^n := by
  simpa [mul_comm] using (add_pow z 1 n).symm

private theorem parity_transform (j n : ℕ) :
    2*(binomialTransform^[j] (fun k => (k % 2 : ℕ)) n) =
      ((j : ℤ)+1)^n - ((j : ℤ)-1)^n := by
  induction j generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_add, zero_sub, one_pow]
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, Nat.even_iff.mp he]
      norm_num
    · rw [ho.neg_one_pow, Nat.odd_iff.mp ho]
      norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply', binomialTransform, Finset.mul_sum]
    have h (k : ℕ) :
        2*((n.choose k : ℤ)*(binomialTransform^[j] (fun i => (i%2 : ℕ)) k)) =
        (n.choose k : ℤ)*(((j : ℤ)+1)^k - ((j : ℤ)-1)^k) := by
      linear_combination (n.choose k : ℤ)*ih k
    simp_rw [h, mul_sub]
    rw [Finset.sum_sub_distrib, binomial_power, binomial_power]
    push_cast
    congr 2
    ring

private theorem general_grid_count (d n : ℕ) :
    (lineCount (d+2) n) * 2 = (d+4)^n - (d+2)^n :=
  (twice_lines d n).symm.trans (words_card d n)

end OMA.S_oeis_a081200

open OMA.S_oeis_a081200 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081200.main := by
  intro n
  have hgeom := general_grid_count 3 n
  have hle : 5^n ≤ 7^n := Nat.pow_le_pow_left (by decide) n
  have hcast := congrArg (fun m : ℕ => (m : ℤ)) hgeom
  change ((lineCount 5 n * 2 : ℕ) : ℤ) = ((7^n-5^n : ℕ) : ℤ) at hcast
  push_cast [Nat.cast_sub hle] at hcast
  have h := parity_transform 6 n
  change 2*a n = 7^n - 5^n at h
  linarith
