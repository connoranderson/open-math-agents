import Shape

open OMA.S_mo_511219
namespace EarDistance

theorem valid_of_cross {n : ℕ} {h g : Fin n × Fin n} (cross : Crosses h g) : IsDiag n h := by
  have := g.1.isLt
  have := g.2.isLt
  simp only [Crosses,Fin.lt_def,IsDiag] at *
  omega

theorem separating_side {n : ℕ} {a b c d : Fin n} (ab : a<b) (bc : b<c) (cd : c<d)
    (g : Fin n × Fin n) (cross : Crosses g (a,c) ∨ Crosses g (b,d))
    (ne1 : g≠(a,c)) (ne2 : g≠(b,d)) :
    ∃ h : Fin n × Fin n, Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
  have pairne (u v x y : Fin n) (h : ¬(u.val=x.val ∧ v.val=y.val)) : (u,v)≠(x,y) := by
    intro e
    exact h ⟨congrArg (fun w : Fin n × Fin n => w.1.val) e,
      congrArg (fun w : Fin n × Fin n => w.2.val) e⟩
  have side (u v : Fin n) (what : (u=a ∧ v=b) ∨ (u=b ∧ v=c) ∨ (u=c ∧ v=d) ∨ (u=a ∧ v=d))
      (cut : Crosses g (u,v)) : ∃ h : Fin n × Fin n, Crosses g h ∧ h≠(a,c) ∧ h≠(b,d) ∧
      ¬Crosses h (a,c) ∧ ¬Crosses h (b,d) ∧
      ∀ z, Crosses h z → Crosses (a,c) z ∨ Crosses (b,d) z := by
    refine ⟨(u,v),cut,pairne u v a c ?_,pairne u v b d ?_,?_,?_,?_⟩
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

theorem barrier {n : ℕ} {d f g : Fin n × Fin n} (old : Crosses d f) (cg : Crosses g d)
    (ne : g≠f) : ∃ h, Crosses g h ∧ h≠d ∧ ¬Crosses h d ∧
      ∀ z, Crosses h z → Crosses d z ∨ Crosses f z := by
  have gn : g≠d := by rintro rfl; simp [Crosses] at cg
  rcases d with ⟨a,c⟩
  rcases f with ⟨b,e⟩
  rcases old with ⟨ab,bc,ce⟩ | ⟨ba,ae,ec⟩
  · obtain ⟨h,cut,nd,_,nc,_,cov⟩ := separating_side ab bc ce g (.inl cg) gn ne
    exact ⟨h,cut,nd,nc,cov⟩
  · obtain ⟨h,cut,_,nd,_,nc,cov⟩ := separating_side ba ae ec g (.inr cg) ne gn
    exact ⟨h,cut,nd,nc,fun z hz => (cov z hz).symm⟩

end EarDistance
