import AllFlips
open Classical Finset OMA.S_mo_511219 EarDistance
namespace AssocMarked

private theorem side_cover {n : ℕ} {u v s : Fin n × Fin n} (uv : Crosses u v)
    (ends : ((s.1=u.1 ∨ s.1=u.2) ∧ (s.2=v.1 ∨ s.2=v.2)) ∨
      ((s.1=v.1 ∨ s.1=v.2) ∧ (s.2=u.1 ∨ s.2=u.2)))
    {z : Fin n × Fin n} (sz : Crosses s z) : Crosses u z ∨ Crosses v z := by
  rcases u with ⟨a,b⟩;rcases v with ⟨c,d⟩;rcases s with ⟨p,q⟩;rcases z with ⟨x,y⟩
  simp only [Crosses,Fin.lt_def,Fin.ext_iff] at *
  omega

set_option maxHeartbeats 2000000 in
/-- In two noncrossing pairs that cross one another completely, one side of a
crossing quadrilateral separates the first pair without cutting the second. -/
theorem four_chord_separator {n : ℕ} {u v f g : Fin n × Fin n} (uv : u≠v) (fg : f≠g)
    (safeU : ¬Crosses u v) (safeV : ¬Crosses f g) (uf : Crosses u f) (ug : Crosses u g)
    (vf : Crosses v f) (vg : Crosses v g) :
    ∃s : Fin n × Fin n, ((Crosses u s ∨ Crosses v s) ∧ ¬Crosses f s ∧ ¬Crosses g s ∧ s≠f ∧ s≠g) ∧
      ∀ z,Crosses s z → Crosses u z ∨ Crosses v z ∨ Crosses f z ∨ Crosses g z := by
  rcases u with ⟨a,b⟩;rcases v with ⟨c,d⟩;rcases f with ⟨e,f⟩;rcases g with ⟨g,h⟩
  by_cases h_ac : a.val<c.val
  · by_cases h_ae : a.val<e.val
    · by_cases h_cg : c.val<g.val
      · by_cases h_eg : e.val<g.val
        · refine ⟨(a,e),?_,?_⟩
          · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
            omega
          · intro z hz
            have hit := side_cover (s:=(a,e)) uf (Or.inl ⟨Or.inl rfl,Or.inl rfl⟩) hz
            tauto
        · refine ⟨(a,g),?_,?_⟩
          · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
            omega
          · intro z hz
            have hit := side_cover (s:=(a,g)) ug (Or.inl ⟨Or.inl rfl,Or.inl rfl⟩) hz
            tauto
      · by_cases h_ge : g.val<e.val
        · refine ⟨(a,h),?_,?_⟩
          · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
            omega
          · intro z hz
            have hit := side_cover (s:=(a,h)) ug (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
            tauto
        · refine ⟨(e,d),?_,?_⟩
          · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
            omega
          · intro z hz
            have hit := side_cover (s:=(e,d)) vf (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
            tauto
    · by_cases h_fh : f.val<h.val
      · refine ⟨(a,f),?_,?_⟩
        · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
          omega
        · intro z hz
          have hit := side_cover (s:=(a,f)) uf (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
          tauto
      · refine ⟨(a,h),?_,?_⟩
        · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
          omega
        · intro z hz
          have hit := side_cover (s:=(a,h)) ug (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
          tauto
  · by_cases h_ca : c.val<a.val
    · by_cases h_ad : a.val<d.val
      · by_cases h_fh : f.val<h.val
        · by_cases h_ae : a.val<e.val
          · refine ⟨(a,h),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(a,h)) ug (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
          · refine ⟨(c,f),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(c,f)) vf (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
        · by_cases h_ag : a.val<g.val
          · refine ⟨(a,f),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(a,f)) uf (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
          · refine ⟨(c,h),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(c,h)) vg (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
      · by_cases h_eg : e.val<g.val
        · refine ⟨(c,f),?_,?_⟩
          · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
            omega
          · intro z hz
            have hit := side_cover (s:=(c,f)) vf (Or.inl ⟨Or.inl rfl,Or.inr rfl⟩) hz
            tauto
        · refine ⟨(g,b),?_,?_⟩
          · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
            omega
          · intro z hz
            have hit := side_cover (s:=(g,b)) ug (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
            tauto
    · by_cases h_bd : b.val<d.val
      · by_cases h_eg : e.val<g.val
        · by_cases h_ag : a.val<g.val
          · refine ⟨(b,h),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(b,h)) ug (Or.inl ⟨Or.inr rfl,Or.inr rfl⟩) hz
              tauto
          · refine ⟨(e,b),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(e,b)) uf (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
        · by_cases h_ae : a.val<e.val
          · refine ⟨(e,d),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(e,d)) vf (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
          · refine ⟨(g,b),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(g,b)) ug (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
      · by_cases h_eg : e.val<g.val
        · by_cases h_ag : a.val<g.val
          · refine ⟨(d,h),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(d,h)) vg (Or.inl ⟨Or.inr rfl,Or.inr rfl⟩) hz
              tauto
          · refine ⟨(e,d),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(e,d)) vf (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
        · by_cases h_ae : a.val<e.val
          · refine ⟨(e,b),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(e,b)) uf (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto
          · refine ⟨(g,d),?_,?_⟩
            · simp only [Crosses,Fin.lt_def,ne_eq,Prod.mk.injEq,Fin.ext_iff] at *
              omega
            · intro z hz
              have hit := side_cover (s:=(g,d)) vg (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩) hz
              tauto

#print axioms four_chord_separator
end AssocMarked
