import NonagonSixFinal
import OctagonSixFinal
set_option maxRecDepth 30000
open Finset OMA.S_mo_511219
namespace PolygonShell.NonagonSix
open PolygonShell.Finite9 PolygonShell.Fifth

theorem attained (c v : ℤ) : allowed c v ↔
    ∃T : Tri 9,(h T T.val:ℤ)=c ∧ Sixth.six (minWeight T) T.val=v := by
  constructor
  · intro ok
    suffices row : ∃r : Fin 27,(classData[r.val]!).1=c ∧ (classData[r.val]!).2.1=v by
      obtain ⟨r,hr,vr⟩:=row
      have eq:=rep_profile r (mask_all r) (count_all r) (class_all r)
      exact ⟨catalog.vertex (rep r),(congrArg Prod.fst eq).trans hr,(congrArg (fun z=>z.2.1) eq).trans vr⟩
    rcases ok with ⟨rfl,hv⟩|⟨rfl,hv⟩|⟨rfl,hv⟩
    · rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · rcases hv with rfl|rfl|rfl <;> decide
    · rcases hv with rfl|rfl|rfl <;> decide
  · rintro ⟨T,rfl,rfl⟩
    exact options_of mask_all count_all class_all T
end PolygonShell.NonagonSix

namespace PolygonShell.OctagonSix
open PolygonShell.Octagon PolygonShell.Fifth

theorem attained (c z v : ℤ) : options c z v ↔
    ∃ T : Tri 8,(h T T.val:ℤ)=c ∧ quintic T T.val=z ∧ Sixth.fiveDelay (minWeight T) (nextWeight T) T.val=v := by
  constructor
  · rintro ⟨t,rfl,rfl,rfl⟩
    have all : ∀t:Fin 11,∃i:Fin 132,idClass[i.val]! = t:=by decide
    obtain ⟨i,hi⟩:=all t
    have eq:=profile_eq i
    rw [hi] at eq
    exact ⟨catalog.vertex i,congrArg Prod.fst eq,congrArg (fun z=>z.2.1) eq,congrArg (fun z=>z.2.2.1) eq⟩
  · rintro ⟨T,rfl,rfl,rfl⟩
    obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
    have eq:=profile_eq i
    exact ⟨idClass[i.val]!,congrArg Prod.fst eq,congrArg (fun z=>z.2.1) eq,congrArg (fun z=>z.2.2.1) eq⟩
end PolygonShell.OctagonSix
#print axioms PolygonShell.NonagonSix.attained
#print axioms PolygonShell.OctagonSix.attained
