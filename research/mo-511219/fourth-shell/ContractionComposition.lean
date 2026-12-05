import AdjacentContraction
open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace AssocContraction

theorem valid_source_of_project {n m : ℕ} {f : Fin n →o Fin m} (onto : Function.Surjective f)
    {d : Diag n} (ok : IsDiag m (projectDiag f d)) : IsDiag n d := by
  obtain ⟨⟨a,b⟩,cross⟩:=crossing_witness ok
  obtain ⟨x,rfl⟩:=onto a
  obtain ⟨y,rfl⟩:=onto b
  exact valid_of_cross (reflects_cross f (e:=d) (h:=(x,y)) cross)

theorem projectFinset_comp {n m k : ℕ} (f : Fin n →o Fin m) (g : Fin m →o Fin k)
    (onto : Function.Surjective g) (S : Finset (Diag n)) :
    projectFinset g (projectFinset f S)=projectFinset (g.comp f) S := by
  ext d
  rw [mem_project,mem_project]
  constructor
  · rintro ⟨⟨e,ef,rfl⟩,ok⟩
    obtain ⟨⟨x,xS,rfl⟩,_⟩:=(mem_project ..).mp ef
    exact ⟨⟨x,xS,rfl⟩,ok⟩
  · rintro ⟨⟨x,xS,rfl⟩,ok⟩
    change IsDiag k (projectDiag g (projectDiag f x)) at ok
    exact ⟨⟨projectDiag f x,(mem_project ..).mpr ⟨⟨x,xS,rfl⟩,valid_source_of_project onto ok⟩,rfl⟩,ok⟩

theorem projectFinset_id {n : ℕ} (S : Finset (Diag n)) (ok : ∀d∈S,IsDiag n d) :
    projectFinset (OrderHom.id : Fin n →o Fin n) S=S := by
  ext d
  rw [mem_project]
  constructor
  · rintro ⟨⟨x,xS,rfl⟩,_⟩
    exact xS
  · intro h
    exact ⟨⟨d,h,rfl⟩,ok d h⟩

#print axioms valid_source_of_project
#print axioms projectFinset_comp
#print axioms projectFinset_id
end AssocContraction
