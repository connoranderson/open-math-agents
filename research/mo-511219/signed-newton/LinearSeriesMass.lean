import Mathlib

/-! A finite weighted coefficient norm. Truncation avoids all convergence assumptions. -/
open Finset PowerSeries
namespace LinearShell
noncomputable section
abbrev Series := PowerSeries ℝ

def term (r : ℝ) (p : Series) (i : ℕ) := |coeff i p| * r^i
def mass (r : ℝ) (M : ℕ) (p : Series) := ∑i∈range (M+1),term r p i

theorem term_nonneg {r : ℝ} (hr : 0≤r) (p : Series) (i : ℕ) : 0≤ term r p i :=
  mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

theorem mass_nonneg {r : ℝ} (hr : 0≤r) (M : ℕ) (p : Series) : 0≤ mass r M p :=
  sum_nonneg (fun i _=>term_nonneg hr p i)

@[simp] theorem mass_zero (r : ℝ) (M : ℕ) : mass r M 0=0 := by simp [mass,term]

@[simp] theorem mass_one (r : ℝ) (M : ℕ) : mass r M 1=1 := by
  unfold mass
  rw [sum_eq_single 0]
  · simp [term]
  · intro i _ ne
    simp [term,PowerSeries.coeff_one,ne]
  · simp

theorem term_le_mass {r : ℝ} (hr : 0≤r) {i M : ℕ} (hi : i≤M) (p : Series) :
    term r p i≤ mass r M p :=
  single_le_sum (fun j _=>term_nonneg hr p j) (mem_range.mpr (by omega))

theorem mass_add_le {r : ℝ} (hr : 0≤r) (M : ℕ) (p q : Series) :
    mass r M (p+q)≤ mass r M p+mass r M q := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold term
  rw [map_add,←add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg hr _)

@[simp] theorem mass_neg (r : ℝ) (M : ℕ) (p : Series) : mass r M (-p)=mass r M p := by
  simp [mass,term]

theorem mass_mul_le {r : ℝ} (hr : 0≤r) (M : ℕ) (p q : Series) :
    mass r M (p*q)≤ mass r M p*mass r M q := by
  classical
  let f (v : ℕ×ℕ) := term r p v.1 * term r q v.2
  have local_bound (k : ℕ) : term r (p*q) k ≤ ∑v∈antidiagonal k,f v := by
    unfold term
    rw [coeff_mul]
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg hr k)).trans
    rw [sum_mul]
    apply le_of_eq
    apply sum_congr rfl
    intro v hv
    have e : v.1+v.2=k := mem_antidiagonal.mp hv
    rw [←e,pow_add,abs_mul]
    dsimp [f,term];ring
  let S:=range (M+1)
  have dis : (↑S : Set ℕ).PairwiseDisjoint (fun k=>antidiagonal k) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro v vi vj
    exact ne ((mem_antidiagonal.mp vi).symm.trans (mem_antidiagonal.mp vj))
  have sub : (S.biUnion antidiagonal)⊆S×ˢS := by
    intro v hv
    obtain ⟨k,hk,mem⟩:=mem_biUnion.mp hv
    have e:=mem_antidiagonal.mp mem
    have hk' : k<M+1:=mem_range.mp hk
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  calc
    mass r M (p*q) ≤ ∑k∈S,∑v∈antidiagonal k,f v:=sum_le_sum (fun k _=>local_bound k)
    _ = ∑v∈S.biUnion antidiagonal,f v:=(sum_biUnion dis).symm
    _ ≤ ∑v∈S×ˢS,f v:=sum_le_sum_of_subset_of_nonneg sub
      (fun v _ _=>mul_nonneg (term_nonneg hr _ _) (term_nonneg hr _ _))
    _ = mass r M p*mass r M q:=by
      simp only [sum_product,f,S,mass,sum_mul,mul_sum]
      exact sum_comm

theorem mass_inverse_bound {r δ : ℝ} (hr : 0≤r) (small : δ<1) (M : ℕ)
    (p : Seriesˣ) (hp : mass r M ((p:Series)-1)≤δ) :
    mass r M ((p⁻¹:Seriesˣ):Series)≤1/(1-δ) := by
  let inv : Series := ↑(p⁻¹)
  have eq : inv = 1 + -(((p:Series)-1)*inv) := by
    dsimp [inv];rw [sub_mul,one_mul,Units.mul_inv];ring
  have b := mass_add_le hr M 1 (-(((p:Series)-1)*inv))
  rw [←eq,mass_one,mass_neg] at b
  have mult := mass_mul_le hr M ((p:Series)-1) inv
  have scale := mul_le_mul_of_nonneg_right hp (mass_nonneg hr M inv)
  apply (le_div_iff₀ (by linarith : 0<1-δ)).mpr
  change mass r M inv*(1-δ)≤1
  nlinarith only [b,mult,scale]

end
end LinearShell
#print axioms LinearShell.mass_inverse_bound
