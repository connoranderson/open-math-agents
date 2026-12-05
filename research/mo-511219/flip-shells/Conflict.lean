import Quad

/-! A flip can conflict only with flips of the four sides of its quadrilateral. -/
open scoped Classical
open Finset OMA.S_mo_511219 EarDistance
namespace AssocFar

private theorem separating_wall {n : ℕ} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (g : Fin n × Fin n) (cross : Crosses g (a,c) ∨ Crosses g (b,d))
    (ne1 : g≠(a,c)) (ne2 : g≠(b,d)) :
    ∃ h ∈ ({(a,b),(b,c),(c,d),(a,d)} : Finset (Fin n × Fin n)), Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
  have pairne (u v x y : Fin n) (h : ¬(u.val=x.val ∧ v.val=y.val)) : (u,v)≠(x,y) := by
    intro e
    exact h ⟨congrArg (fun w : Fin n × Fin n => w.1.val) e,
      congrArg (fun w : Fin n × Fin n => w.2.val) e⟩
  have side (u v : Fin n) (what : (u=a ∧ v=b) ∨ (u=b ∧ v=c) ∨ (u=c ∧ v=d) ∨ (u=a ∧ v=d))
      (cut : Crosses g (u,v)) : ∃ h ∈ ({(a,b),(b,c),(c,d),(a,d)} : Finset (Fin n × Fin n)), Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
    have mem : (u,v) ∈ ({(a,b),(b,c),(c,d),(a,d)} : Finset (Fin n × Fin n)) := by
      rcases what with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    refine ⟨(u,v),mem,cut,pairne u v a c ?_,pairne u v b d ?_,?_,?_,?_⟩
    all_goals
      simp only [Crosses, Fin.lt_def, Fin.ext_iff] at *
    all_goals omega
  by_cases c1 : Crosses g (a,b)
  · exact side a b (.inl ⟨rfl,rfl⟩) c1
  by_cases c2 : Crosses g (b,c)
  · exact side b c (.inr (.inl ⟨rfl,rfl⟩)) c2
  by_cases c3 : Crosses g (c,d)
  · exact side c d (.inr (.inr (.inl ⟨rfl,rfl⟩))) c3
  apply side a d (.inr (.inr (.inr ⟨rfl,rfl⟩)))
  rcases g with ⟨u,v⟩
  have n1 : ¬(u.val=a.val ∧ v.val=c.val) := fun h => ne1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have n2 : ¬(u.val=b.val ∧ v.val=d.val) := fun h => ne2 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  simp only [Crosses,Fin.lt_def,Fin.ext_iff] at *
  omega

private theorem four_walls {n : ℕ} {e f : Fin n × Fin n} (ef : Crosses e f) :
    ∃ Q : Finset (Fin n × Fin n), Q.card ≤ 4 ∧
      ∀ g, Crosses f g → g ≠ e → g ≠ f →
        ∃ s ∈ Q, Crosses g s ∧ ¬Crosses s e ∧
          ∀z, Crosses s z → Crosses e z ∨ Crosses f z := by
  rcases e with ⟨a,c⟩
  rcases f with ⟨b,d⟩
  rcases ef with ⟨ab,bc,cd⟩|⟨ba,ad,dc⟩
  · refine ⟨{(a,b),(b,c),(c,d),(a,d)},card_le_four,?_⟩
    intro g fg ge gf
    obtain ⟨s,sm,gs,_,_,se,_,cover⟩ := separating_wall ab bc cd g (.inr fg.symm) ge gf
    exact ⟨s,sm,gs,se,cover⟩
  · refine ⟨{(b,a),(a,d),(d,c),(b,c)},card_le_four,?_⟩
    intro g fg ge gf
    obtain ⟨s,sm,gs,_,_,_,se,cover⟩ := separating_wall ba ad dc g (.inl fg.symm) gf ge
    exact ⟨s,sm,gs,se,fun z hit => (cover z hit).symm⟩

theorem conflict_degree {n : ℕ} (T : Tri n) (φ : (Fin n × Fin n) → (Fin n × Fin n))
    (hφ : ∀e ∈ T.val, ∀z ∈ T.val, Crosses (φ e) z ↔ z=e)
    (e : Fin n × Fin n) (he : e∈T.val) :
    (T.val.filter (fun b => Crosses (φ e) (φ b))).card ≤ 4 := by
  classical
  have crosses (i) (hi : i∈T.val) : Crosses (φ i) i := (hφ i hi i hi).mpr rfl
  obtain ⟨Q,small,walls⟩ := four_walls (crosses e he).symm
  apply (Finset.card_le_card ?_).trans small
  intro b hb
  have ⟨bt,cross⟩ := Finset.mem_filter.mp hb
  have be : φ b ≠ e := by
    intro eq
    exact T.prop.2.1 _ he _ bt (eq ▸ crosses b bt)
  have bf : φ b ≠ φ e := by
    intro eq
    rw [eq] at cross
    simp [Crosses] at cross
  obtain ⟨s,sm,bs,se,cover⟩ := walls _ cross be bf
  have st : s∈T.val := by
    by_contra miss
    obtain ⟨z,zt,sz⟩ := T.prop.2.2 s (valid_of_cross bs.symm) miss
    rcases cover z sz with ez|fz
    · exact T.prop.2.1 _ he _ zt ez
    · exact se ((hφ e he z zt).mp fz ▸ sz)
  exact (hφ b bt s st).mp bs ▸ sm

end AssocFar
#print axioms AssocFar.conflict_degree
