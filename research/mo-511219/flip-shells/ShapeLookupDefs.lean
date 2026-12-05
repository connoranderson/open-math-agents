import Mathlib

/-! Classification of three- or four-edge paths on at most five vertices. The
finite checks enumerate only families of ordinary two-element edges. -/
open Finset
namespace ShapeLookup

variable {α : Type*} [DecidableEq α]

def touching (P : Finset (Finset α)) : Prop :=
  ∃a∈P,∃b∈P,a≠b ∧ (a∩b).Nonempty

instance (P : Finset (Finset α)) : Decidable (touching P) := by unfold touching;infer_instance

def meetCount (M : Finset (Finset α)) : ℕ :=
  ((M.powersetCard 2).filter touching).card

def linked (M : Finset (Finset α)) : Prop :=
  M.Nonempty ∧ ∀L∈M.powerset,L.Nonempty → (M\L).Nonempty →
    ∃a∈L,∃b∈M\L,(a∩b).Nonempty

instance (M : Finset (Finset α)) : Decidable (linked M) := by unfold linked;infer_instance

def path3 (M : Finset (Finset α)) : Prop :=
  ∃a b c d : α,[a,b,c,d].Nodup ∧ M={{a,b},{b,c},{c,d}}

def path4 (M : Finset (Finset α)) : Prop :=
  ∃a b c d e : α,[a,b,c,d,e].Nodup ∧ M={{a,b},{b,c},{c,d},{d,e}}

instance [Fintype α] (M : Finset (Finset α)) : Decidable (path3 M) := by unfold path3;infer_instance
instance [Fintype α] (M : Finset (Finset α)) : Decidable (path4 M) := by unfold path4;infer_instance

end ShapeLookup
