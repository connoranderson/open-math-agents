import RadiusAPI

/-! The four-point circumradius obstruction in the original planar statement. -/
open Classical Finset EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour
namespace ErdosFourDirections
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

structure SevenPoints where
  p : Fin 7 → Plane
  inj : Function.Injective p
  gp : InGeneralPosition ((Finset.univ.image p : Finset Plane) : Set Plane)
  bad : ∀ Y ⊆ Finset.univ.image p, Y.card=4 → ¬HasDistinctCircumradii Y

noncomputable def SevenPoints.radius (m : SevenPoints) (a b c : Fin 7) : ℝ :=
  rad {m.p a,m.p b,m.p c}

theorem upper_of_no_seven (excluded : SevenPoints → False) : Erdos827.n 4 ≤ 7 := by
  classical
  apply Erdos827.n_le
  intro X size gp
  by_contra! bad
  let e:=X.equivFinOfCardEq size
  let p (i : Fin 7) : Plane:=(e.symm i).1
  have inj : Function.Injective p:=Subtype.val_injective.comp e.symm.injective
  have im : univ.image p=X := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp h
      exact (e.symm i).2
    · intro hx
      exact mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,by simp [p]⟩
  exact excluded ⟨p,inj,im ▸ gp,im ▸ bad⟩

theorem faces {a b c d : Plane} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) {T : Finset Plane} (sub : T⊆{a,b,c,d}) (t3 : T.card=3) :
    T={a,b,c} ∨ T={a,b,d} ∨ T={a,c,d} ∨ T={b,c,d} := by
  classical
  let Q : Finset Plane:={a,b,c,d}
  have q4 : Q.card=4 := by simp [Q,ab,ac,ad,bc,bd,cd]
  have loss := card_sdiff_add_card_eq_card sub
  change (Q \ T).card+T.card=Q.card at loss
  obtain ⟨z,one⟩:=card_eq_one.mp (show (Q \ T).card=1 by omega)
  have hit : z∈Q \ T := by rw [one];simp
  obtain ⟨zq,zt⟩:=mem_sdiff.mp hit
  have tEq : T=Q.erase z := by
    ext x
    constructor
    · intro h
      exact mem_erase.mpr ⟨fun e=>zt (e ▸ h),sub h⟩
    · intro h
      by_contra htn
      have leaf : x∈Q \ T:=mem_sdiff.mpr ⟨(mem_erase.mp h).2,htn⟩
      rw [one,mem_singleton] at leaf
      exact (mem_erase.mp h).1 leaf
  simp only [Q,mem_insert,mem_singleton] at zq
  rcases zq with rfl|rfl|rfl|rfl <;> rw [tEq] <;>
    simp [Q,erase_insert_of_ne,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

/-- The alternatives are indexed by their common edge, in the order AB, AC, AD, BC, BD, CD. -/
theorem SevenPoints.quartet (m : SevenPoints) {a b c d : Fin 7}
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    m.radius a b c=m.radius a b d ∨ m.radius a b c=m.radius a c d ∨
    m.radius a b d=m.radius a c d ∨ m.radius a b c=m.radius b c d ∨
    m.radius a b d=m.radius b c d ∨ m.radius a c d=m.radius b c d := by
  classical
  have e1:=m.inj.ne ab
  have e2:=m.inj.ne ac
  have e3:=m.inj.ne ad
  have e4:=m.inj.ne bc
  have e5:=m.inj.ne bd
  have e6:=m.inj.ne cd
  let Y : Finset Plane:={m.p a,m.p b,m.p c,m.p d}
  have sub : Y⊆univ.image m.p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact mem_image_of_mem _ (mem_univ _)
    rcases mem_insert.mp hp with rfl|hp
    · exact mem_image_of_mem _ (mem_univ _)
    rcases mem_insert.mp hp with rfl|hp
    · exact mem_image_of_mem _ (mem_univ _)
    · exact mem_singleton.mp hp ▸ mem_image_of_mem _ (mem_univ _)
  have bad:=m.bad Y sub (by simp [Y,e1,e2,e3,e4,e5,e6])
  by_contra! no
  apply bad
  intro T ht U hu t3 u3 neq r tr ur
  have eq : rad T=rad U := (rad_agrees m.gp (ht.trans sub) t3 tr).trans
    (rad_agrees m.gp (hu.trans sub) u3 ur).symm
  simp only [SevenPoints.radius] at no
  obtain ⟨n1,n2,n3,n4,n5,n6⟩:=no
  rcases faces e1 e2 e3 e4 e5 e6 ht t3 with rfl|rfl|rfl|rfl <;>
    rcases faces e1 e2 e3 e4 e5 e6 hu u3 with rfl|rfl|rfl|rfl <;> first | exact neq rfl | exact n1 eq | exact n1 eq.symm | exact n2 eq | exact n2 eq.symm | exact n3 eq | exact n3 eq.symm | exact n4 eq | exact n4 eq.symm | exact n5 eq | exact n5 eq.symm | exact n6 eq | exact n6 eq.symm

#print axioms SevenPoints.quartet
#print axioms upper_of_no_seven
end ErdosFourDirections
