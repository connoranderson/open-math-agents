import Mathlib

/-! # Total unimodularity of the homogeneous vertex matrix of a simplex prism -/

namespace PolytopeCount.Prism

def ones (r : ℕ) : Matrix Unit (Fin r) ℤ := Matrix.of fun _ _ => 1

theorem ones_unimodular (r : ℕ) : (ones r).IsTotallyUnimodular := by
  intro k f g hf _
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_unit] at h
  interval_cases k
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp [Matrix.submatrix, ones]⟩

def upper (r : ℕ) : Matrix (Fin r ⊕ Unit) (Fin r) ℤ := Matrix.fromRows 1 (ones r)

def selectColumn {r : ℕ} (p : Fin r × Bool) : (Fin r ⊕ Unit) ⊕ Fin r :=
  if p.2 then .inr p.1 else .inl (.inl p.1)

def vertices (r : ℕ) : Matrix (Fin r ⊕ Unit) (Fin r × Bool) ℤ :=
  (Matrix.fromCols 1 (upper r)).submatrix id selectColumn

theorem base_coordinates (r : ℕ) (i j : Fin r) (t : Bool) :
    vertices r (.inl i) (j,t) = if i = j then 1 else 0 := by
  cases t <;> simp [vertices, selectColumn, upper, Matrix.one_apply]

theorem height_coordinate (r : ℕ) (j : Fin r) (t : Bool) :
    vertices r (.inr ()) (j,t) = if t then 1 else 0 := by
  cases t <;> simp [vertices, selectColumn, upper, ones]

theorem vertices_unimodular (r : ℕ) : (vertices r).IsTotallyUnimodular :=
  (ones_unimodular r).one_fromRows.one_fromCols.submatrix _ _

theorem prism_minor (r k : ℕ) (f : Fin k → Fin r ⊕ Unit) (g : Fin k → Fin r × Bool) :
    ((vertices r).submatrix f g).det ∈ Set.range SignType.cast :=
  (Matrix.isTotallyUnimodular_iff _).mp (vertices_unimodular r) k f g

def partialSum (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, x i

theorem staircase (r : ℕ) (hr : 0 < r) (x : ℕ → ℝ) (hx : ∀ i < r, 0 ≤ x i)
    (hbase : partialSum x r = 1) (y : ℝ) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    ∃ k < r, ∃ top : ℕ → ℝ,
      (∀ i < r, 0 ≤ top i ∧ top i ≤ x i) ∧ partialSum top r = y ∧
      (∀ i < k, top i = x i) ∧ (∀ i, k < i → top i = 0) := by
  classical
  have h : ∃ k : ℕ, k < r ∧ y ≤ partialSum x (k+1) := by
    refine ⟨r-1,by omega,?_⟩
    simpa [Nat.sub_add_cancel hr,hbase] using hy₁
  let k := Nat.find h
  obtain ⟨hk,hhigh⟩ : k < r ∧ y ≤ partialSum x (k+1) := Nat.find_spec h
  have hlow : partialSum x k ≤ y := by
    by_cases he : k = 0
    · simpa [he,partialSum] using hy₀
    · have hmin := Nat.find_min h (m := k-1) (by change k-1<k; omega)
      have hh : k-1+1 = k := by omega
      rw [hh] at hmin
      exact le_of_lt (lt_of_not_ge (fun hy => hmin ⟨by omega,hy⟩))
  have hup : y ≤ partialSum x k + x k := by simpa [partialSum,Finset.sum_range_succ] using hhigh
  let top (i : ℕ) := (if i < k then x i else 0) + (if i = k then y - partialSum x k else 0)
  refine ⟨k,hk,top,?_,?_,?_,?_⟩
  · intro i hi
    rcases lt_trichotomy i k with hlt | he | hgt
    · simp [top,hlt,hlt.ne,hx i hi]
    · subst i
      simp [top,sub_nonneg.mpr hlow,sub_le_iff_le_add.mpr (by linarith : y ≤ x k + partialSum x k)]
    · simp [top,hgt.not_gt,hgt.ne',hx i hi]
  · have hf : (Finset.range r).filter (fun i => i < k) = Finset.range k := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    simp only [partialSum,top,Finset.sum_add_distrib]
    rw [← Finset.sum_filter, hf]
    simp [Finset.sum_ite_eq',Finset.mem_range.mpr hk]
  · intro i hi
    simp [top,hi,hi.ne]
  · intro i hi
    simp [top,hi.not_gt,hi.ne']

end PolytopeCount.Prism

#print axioms PolytopeCount.Prism.prism_minor
#print axioms PolytopeCount.Prism.staircase
