import TriangleParts
/-! Enumeration of every fan shell in the native maximal-noncrossing-diagonal model. -/
open OMA.S_mo_511219 EarDistance AssocShell
namespace AssocEnum

private theorem fiber_equiv (m : ℕ) (s : Fin (m+1)) : ∃ e :
    (Tri (m+2-s.val) × Tri (s.val+2)) ≃ {U : Tri (m+3) // Root.rightIndex U=s},
    ∀P,raw (e P).val=raw P.1+s.val := by
  rcases s with ⟨b,lt⟩
  obtain ⟨a,rfl⟩ : ∃a,m=a+b := ⟨m-b,by omega⟩
  change ∃e : (Tri (a+b+2-b) × Tri (b+2)) ≃ {U : Tri (a+b+3) // Root.rightIndex U=⟨b,lt⟩},
    ∀P,raw (e P).val=raw P.1+b
  rw [show a+b+2-b=a+2 by omega]
  let eqv := (Root.piecesEquiv a b).trans (Equiv.subtypeEquivRight
    (q:=fun U : Tri (a+b+3) => Root.rightIndex U=⟨b,lt⟩) (fun _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩))
  exact ⟨eqv,Root.pieces_raw a b⟩

noncomputable def splitRoot (m : ℕ) : RootSplit m := by
  choose E mass using fiber_equiv m
  let e : Pieces m ≃ Tri (m+3) := (Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv Root.rightIndex)
  refine ⟨e.symm,?_⟩
  intro U
  obtain ⟨x,rfl⟩ := e.surjective U
  rw [e.symm_apply_apply]
  exact mass x.1 x.2

theorem fan_count (n k : ℕ) (hn : 2≤n) :
    (Set.ncard {U : Tri n | raw U=k}:ℤ)=F n k := fan_of_splits splitRoot hn k

theorem fan_integer (n : ℕ) (hn : 2≤n) (d : ℤ) :
    (Set.ncard {U : Tri n | (raw U:ℤ)=d}:ℤ) = if 0≤d then F n d.toNat else 0 := by
  cases d with
  | ofNat k => simpa using fan_count n k hn
  | negSucc k => simp

theorem triangulation_count (s : ℕ) : Nat.card (Tri (s+2))=catalan s :=
  polygon_card splitRoot s

end AssocEnum
#print axioms AssocEnum.fan_count
#print axioms AssocEnum.triangulation_count
#print axioms AssocEnum.fan_integer
