import ChordWeak
import Erdos827Bound.FourWeakThreshold

/-! Additive notation for the multiplicative group of unoriented complex edge directions. -/
open Complex EuclideanGeometry Erdos827 RectangularCircumradii ChordDirections ErdosFourDirections
open scoped ComplexConjugate
namespace SevenDirections

abbrev I := Fin 7

def paired {G : Type*} [AddCommGroup G] (e : I → I → G) (a b c d : I) : Prop :=
  e a c + e a d - e b c - e b d = 0

structure Model (G : Type*) [AddCommGroup G] where
  e : I → I → G
  symm : ∀ a b, e a b = e b a
  separate : ∀ {a b c d}, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    e a c + e b d - e b c - e a d ≠ 0
  choices : ∀ {a b c d}, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    paired e a b c d ∨ paired e a c b d ∨ paired e a d b c ∨
    paired e b c a d ∨ paired e b d a c ∨ paired e c d a b

def Model.relabel {G : Type*} [AddCommGroup G] (m : Model G) (f : I → I) (inj : Function.Injective f) : Model G where
  e a b := m.e (f a) (f b)
  symm a b := m.symm (f a) (f b)
  separate ab ac ad bc bd cd := m.separate (inj.ne ab) (inj.ne ac) (inj.ne ad) (inj.ne bc) (inj.ne bd) (inj.ne cd)
  choices ab ac ad bc bd cd := m.choices (inj.ne ab) (inj.ne ac) (inj.ne ad) (inj.ne bc) (inj.ne bd) (inj.ne cd)

private theorem edge_nonzero {a b : ℂ} (ab : a≠b) : edge a b ≠ 0 := by
  unfold edge
  exact div_ne_zero (sub_ne_zero.mpr ab) (by simpa only [map_zero] using (starRingEnd ℂ).injective.ne (sub_ne_zero.mpr ab))

noncomputable def unitDir (m : WeakSevenPoints) (a b : I) : ℂˣ :=
  if h : a=b then 1 else Units.mk0 _ (edge_nonzero (toComplex.injective.ne (m.inj.ne h)))

private theorem coe_dir (m : WeakSevenPoints) {a b : I} (h : a≠b) :
    (unitDir m a b : ℂ) = edge (toComplex (m.p a)) (toComplex (m.p b)) := by simp [unitDir,h]

noncomputable def ofPoints (m : WeakSevenPoints) : Model (Additive ℂˣ) := by
  let e (a b : I) : Additive ℂˣ := Additive.ofMul (unitDir m a b)
  refine ⟨e,?_,?_,?_⟩
  · intro a b
    by_cases h : a=b
    · simp [h]
    · apply congrArg Additive.ofMul
      apply Units.ext
      simpa only [coe_dir m h,coe_dir m (Ne.symm h)] using edge_comm (toComplex (m.p a)) (toComplex (m.p b))
  · intro a b c d ab ac ad bc bd cd h
    have eq : e a c + e b d = e b c + e a d := by rw [← sub_eq_zero]; abel_nf at h ⊢; exact h
    have hu : unitDir m a c * unitDir m b d=unitDir m b c * unitDir m a d := congrArg Additive.toMul eq
    have hz := congrArg (fun u : ℂˣ => (u : ℂ)) hu
    exact weak_model_uncrossed m ab ac ad bc bd cd (by simpa only [Units.val_mul,coe_dir m ac,coe_dir m bd,coe_dir m bc,coe_dir m ad] using hz)
  · have val {a b c d : I} (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
        (h : equalFiniteRadii {m.p a,m.p b,m.p c} {m.p a,m.p b,m.p d}) : paired e a b c d := by
      obtain ⟨r,t,u⟩ := h
      have ins i : m.p i∈Finset.univ.image m.p := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have he := paired_chord m.noCircle (ins a) (ins b) (ins c) (ins d) (m.inj.ne ab) (m.inj.ne ac)
        (m.inj.ne ad) (m.inj.ne bc) (m.inj.ne bd) (m.inj.ne cd) t u
      have hu : unitDir m a c * unitDir m a d=unitDir m b c * unitDir m b d := by
        apply Units.ext
        simpa only [Units.val_mul,coe_dir m ac,coe_dir m ad,coe_dir m bc,coe_dir m bd] using he
      have hh : e a c + e a d=e b c + e b d := congrArg Additive.ofMul hu
      unfold paired
      rw [hh]
      abel
    intro a b c d ab ac ad bc bd cd
    rcases m.finite_quartet ab ac ad bc bd cd with h|h|h|h|h|h
    · left; apply val ab ac ad bc bd cd
      exact h
    · right; left; apply val ac ab ad bc.symm cd bd
      convert h using 1
      ext z
      simp
      tauto
    · right; right; left; apply val ad ab ac bd.symm cd.symm bc
      convert h using 1 <;> ext z <;> simp <;> tauto
    · right; right; right; left; apply val bc ab.symm bd ac.symm cd ad
      convert h using 1
      ext z
      simp
      tauto
    · right; right; right; right; left; apply val bd ab.symm bc ad.symm cd.symm ac
      convert h using 1 <;> ext z <;> simp <;> tauto
    · right; right; right; right; right; apply val cd ac.symm bc.symm ad.symm bd.symm ab
      convert h using 1 <;> ext z <;> simp <;> tauto

end SevenDirections
#print axioms SevenDirections.ofPoints
