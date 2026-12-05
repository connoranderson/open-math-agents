import ChordDirections
import Erdos827Bound.FourWeakGeometry

/-! Chord direction products turn repeated radii into exact real-angle equations. -/

open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii ErdosFourDirections

namespace ConvexFivePlane
noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp ((2*(t:ℂ))*Complex.I)

theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase
  rw [←Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem phase_period {a b : ℝ} (he : phase a=phase b) :
    ∃ k : ℤ, a-b=k*Real.pi := by
  obtain ⟨k,hk⟩:=Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨k,?_⟩
  have hi:=congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hi
  linarith

structure Data where
  p : Fin 5→Plane
  inj : Function.Injective p
  gp : InGeneralPosition ((univ.image p : Finset Plane) : Set Plane)
  ang : Fin 5→Fin 5→ℝ
  symm : ∀i j,i≠j → ang i j=ang j i
  line : ∀i j,i≠j → phase (ang i j)=ChordDirections.edge (toComplex (p i)) (toComplex (p j))
  ordered : ∀ a b x,a<b → x≠a → x≠b → 0<ang b x-ang a x ∧ ang b x-ang a x<Real.pi

namespace Data

def turn (L : Data) (i j : Fin 5) := if i≤j then L.ang i j else L.ang j i

theorem turn_eq (L : Data) (i j : Fin 5) : L.turn i j=L.ang i j := by
  unfold turn
  split_ifs with order
  · rfl
  · exact L.symm j i (fun e=> order (le_of_eq e.symm))

theorem in_sites (L : Data) (i : Fin 5) : L.p i∈univ.image L.p := mem_image_of_mem _ (mem_univ _)

theorem opposite (L : Data) {a b c d : Fin 5} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    L.turn a c+L.turn b d ≠ L.turn b c+L.turn a d := by
  intro h
  simp only [turn_eq] at h
  have e:=congrArg phase h
  rw [phase_add,phase_add,L.line _ _ ac,L.line _ _ bd,L.line _ _ bc,L.line _ _ ad] at e
  exact ChordDirections.uncrossed L.gp (L.in_sites a) (L.in_sites b) (L.in_sites c) (L.in_sites d)
    (L.inj.ne ab) (L.inj.ne ac) (L.inj.ne ad) (L.inj.ne bc) (L.inj.ne bd) (L.inj.ne cd) e

theorem gap (L : Data) {a b x : Fin 5} (ab : a<b) (xa : x≠a) (xb : x≠b) :
    0<L.turn b x-L.turn a x ∧ L.turn b x-L.turn a x<Real.pi := by
  simpa only [turn_eq] using L.ordered a b x ab xa xb

theorem reflected (L : Data) {a b c d : Fin 5} (ab : a<b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (same : equalFiniteRadii {L.p a,L.p b,L.p c} {L.p a,L.p b,L.p d}) :
    L.turn b c+L.turn b d-L.turn a c-L.turn a d-Real.pi=0 := by
  obtain ⟨r,w1,w2⟩:=same
  have line:=ChordDirections.paired_chord L.gp.2 (L.in_sites a) (L.in_sites b) (L.in_sites c)
    (L.in_sites d) (L.inj.ne ab.ne) (L.inj.ne ac) (L.inj.ne ad) (L.inj.ne bc)
    (L.inj.ne bd) (L.inj.ne cd) w1 w2
  rw [←L.line _ _ ac,←L.line _ _ ad,←L.line _ _ bc,←L.line _ _ bd,←phase_add,←phase_add] at line
  obtain ⟨k,hk⟩:=phase_period line.symm
  have gc:=L.ordered a b c ab ac.symm bc.symm
  have gd:=L.ordered a b d ab ad.symm bd.symm
  have kp : (0:ℝ)<k := by
    apply (mul_pos_iff_of_pos_right Real.pi_pos).mp
    linarith
  have ku : (k:ℝ)<2 := by
    apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
    linarith
  have kpos : 0<k := by exact_mod_cast kp
  have klt : k<2 := by exact_mod_cast ku
  have ke : k=1 := by omega
  rw [ke,Int.cast_one,one_mul] at hk
  simp only [turn_eq]
  linarith

end Data
end
end ConvexFivePlane
#print axioms ConvexFivePlane.Data.opposite
#print axioms ConvexFivePlane.Data.reflected
