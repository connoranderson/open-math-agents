import ConvexFiveModel

/-! A poor four-site facet supplies one of the six directions in the certificate. -/

open Classical Finset RectangularCircumradii EuclideanGeometry Erdos827 ErdosFourDirections

namespace ConvexFivePlane
namespace Data
noncomputable section

def joined (L : Data) (a b c d : Fin 5) : Prop :=
  L.turn b c+L.turn b d-L.turn a c-L.turn a d-Real.pi=0

theorem poor_angles (L : Data) {a b c d : Fin 5}
    (ab : a<b) (bc : b<c) (cd : c<d)
    (bad : ¬ HasDistinctCircumradii {L.p a,L.p b,L.p c,L.p d}) :
    L.joined a b c d ∨ L.joined a c b d ∨ L.joined a d b c ∨
    L.joined b c a d ∨ L.joined b d a c ∨ L.joined c d a b := by
  have ac:=ab.trans bc
  have bd:=bc.trans cd
  have ad:=ac.trans cd
  obtain h|h|h|h|h|h := finite_quartet (L.inj.ne ab.ne) (L.inj.ne ac.ne)
    (L.inj.ne ad.ne) (L.inj.ne bc.ne) (L.inj.ne bd.ne) (L.inj.ne cd.ne) bad
  · exact (Or.inl (L.reflected ab ac.ne ad.ne bc.ne bd.ne cd.ne h))
  · exact (Or.inr (Or.inl (L.reflected ac ab.ne ad.ne bc.ne' cd.ne bd.ne (by
      convert h using 1
      all_goals ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))))
  · exact (Or.inr (Or.inr (Or.inl (L.reflected ad ab.ne ac.ne bd.ne' cd.ne' bc.ne (by
      convert h using 1
      all_goals ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (L.reflected bc ab.ne' bd.ne ac.ne' cd.ne ad.ne (by
      convert h using 1
      all_goals ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (L.reflected bd ab.ne' bc.ne ad.ne' cd.ne' ac.ne (by
      convert h using 1
      all_goals ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (L.reflected cd ac.ne' bc.ne' ad.ne' bd.ne' ab.ne (by
      convert h using 1
      all_goals ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)))))))

theorem rainbow (L : Data) :
    ∃Y⊆univ.image L.p,Y.card=4 ∧ HasDistinctCircumradii Y := by
  classical
  by_contra! none
  have facet {a b c d : Fin 5} (ab : a<b) (bc : b<c) (cd : c<d) :
      ¬HasDistinctCircumradii {L.p a,L.p b,L.p c,L.p d} := by
    apply none
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨L.in_sites a,L.in_sites b,L.in_sites c,L.in_sites d⟩
    · simp [L.inj.ne ab.ne,L.inj.ne (ab.trans bc).ne,L.inj.ne (ab.trans (bc.trans cd)).ne,
        L.inj.ne bc.ne,L.inj.ne (bc.trans cd).ne,L.inj.ne cd.ne]
  apply ConvexFiveDirections.good_quartet L.model
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact L.poor_angles (a:=0) (b:=1) (c:=2) (d:=3) (by decide) (by decide)
      (by decide) (facet (by decide) (by decide) (by decide))
  · exact L.poor_angles (a:=0) (b:=1) (c:=2) (d:=4) (by decide) (by decide)
      (by decide) (facet (by decide) (by decide) (by decide))
  · exact L.poor_angles (a:=0) (b:=1) (c:=3) (d:=4) (by decide) (by decide)
      (by decide) (facet (by decide) (by decide) (by decide))
  · exact L.poor_angles (a:=0) (b:=2) (c:=3) (d:=4) (by decide) (by decide)
      (by decide) (facet (by decide) (by decide) (by decide))
  · exact L.poor_angles (a:=1) (b:=2) (c:=3) (d:=4) (by decide) (by decide)
      (by decide) (facet (by decide) (by decide) (by decide))

end
end Data

/-- Infinite-radius conventions are unnecessary under the stated general position.
The phase, symmetry and open interval hypotheses are precisely the chord lift. -/
theorem rainbow_of_lift (p : Fin 5→Plane) (inj : Function.Injective p)
    (gp : InGeneralPosition ((univ.image p : Finset Plane) : Set Plane))
    (ang : Fin 5→Fin 5→ℝ) (symm : ∀i j,i≠j → ang i j=ang j i)
    (line : ∀i j,i≠j → Complex.exp ((2*(ang i j:ℂ))*Complex.I)=
      ChordDirections.edge (toComplex (p i)) (toComplex (p j)))
    (ordered : ∀a b x,a<b → x≠a → x≠b → 0<ang b x-ang a x ∧ ang b x-ang a x<Real.pi) :
    ∃Y⊆univ.image p,Y.card=4 ∧ HasDistinctCircumradii Y :=
  Data.rainbow ⟨p,inj,gp,ang,symm,line,ordered⟩

end ConvexFivePlane
#print axioms ConvexFivePlane.Data.poor_angles
#print axioms ConvexFivePlane.rainbow_of_lift
