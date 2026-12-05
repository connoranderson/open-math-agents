import NewtonChart
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.NewtonFootprints

def digit (word base key:ℕ) : ℕ := word/base^key%base

theorem count_packed {n N h M:ℕ} (C:Catalog n N) (root:Fin N) (f:Fin h ↪ Diag n)
    (encode:Finset (Fin h)→Fin M) (m:Fin N→Fin M) (d:Fin N→ℕ) (base word:ℕ)
    (large:N<base)
    (dist:∀j,(assoc n).Reachable (C.vertex root) (C.vertex j) ∧ (assoc n).dist (C.vertex root) (C.vertex j)=d j)
    (lost:∀j P,C.row root\C.row j=P.map f ↔ m j=encode P)
    (packed:PackedChart.pack base univ (fun j=>(m j).val+M*d j)=word) (P:Finset (Fin h)) (k:ℕ) :
    residual (C.vertex root) (P.map f) k=digit word base ((encode P).val+M*k) := by
  rw [digit,←packed,PackedChart.digit_count _ _ _ (by simpa using large)]
  apply C.count_at
  intro j
  obtain ⟨reach,eq⟩:=dist j
  change ((assoc n).Reachable _ _ ∧ (assoc n).dist _ _=k) ∧ C.row root\C.row j=P.map f ↔ _
  rw [eq,lost,and_iff_right reach,Fin.ext_iff]
  refine ⟨fun h=>by rw [h.1,h.2],fun e=>?_⟩
  have Mpos : 0<M := (m j).pos
  have md:=congrArg (·%M) e
  have dd:=congrArg (·/M) e
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (m j).isLt,Nat.mod_eq_of_lt (encode P).isLt] at md
  simp only [Nat.add_mul_div_left _ _ Mpos,Nat.div_eq_of_lt (m j).isLt,Nat.div_eq_of_lt (encode P).isLt,zero_add] at dd
  exact ⟨dd,md⟩

theorem polySix_congr {f g:ℕ→ℤ} (e:∀ j:Fin 7,f j.val=g j.val) : polySix f=polySix g := by
  unfold polySix
  rw [show f 1=g 1 from e ⟨1,by decide⟩,show f 2=g 2 from e ⟨2,by decide⟩,show f 3=g 3 from e ⟨3,by decide⟩,show f 4=g 4 from e ⟨4,by decide⟩,show f 5=g 5 from e ⟨5,by decide⟩,show f 6=g 6 from e ⟨6,by decide⟩]

theorem prepared (h:ℕ) (counts:Finset (Fin h)→ℕ→ℕ) (fast:Finset (Fin h)→ℕ→ℕ)
    (e:∀A,∀j:Fin 7,fast A j.val=∑P∈A.powerset,counts P j.val) :
    BooleanDiff.diff (fun A=>newtonInt (fun j=>∑P∈A.powerset,(counts P j:ℤ)) 5) univ=
      BooleanDiff.diff (fun A=>polySix (fun j=>(fast A j:ℤ))) univ := by
  apply BooleanDiff.congr_on;intro A _
  let v (j:ℕ):=∑P∈A.powerset,(counts P j:ℤ)
  change newtonInt v 5=polySix _
  rw [show newtonInt v 5=polySix v from logSix v]
  apply polySix_congr
  intro j;change (∑P∈A.powerset,(counts P j.val:ℤ))=(fast A j.val:ℤ)
  rw [e,Nat.cast_sum]

end PolygonShell.NewtonFootprints
#print axioms PolygonShell.NewtonFootprints.count_packed
