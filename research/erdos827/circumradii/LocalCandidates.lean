import WedgeTransport
import WedgeRooted
open Finset
namespace LinkWedges
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]
abbrev Flag (α : Type*) := Finset α × Finset (Finset α)

def barePairs (X : Finset α) (k : ℕ) :=
  ((X.powersetCard 3).powersetCard 2).filter (fun p => (support p).card=k)

def bareFlags (X : Finset α) : Finset (Flag α) :=
  (X.powersetCard 3 ×ˢ (X.powersetCard 3).powersetCard 2).filter
    (fun w => ∀ U∈w.2, U≠w.1 ∧ (w.1∪U).card=4)

def bareRoot (Y : Finset α) (a : α) :=
  (bareFlags Y).filter (fun w => (support w.2).card=5 ∧ a∈w.1 ∧ ∀ U∈w.2, a∈U)

def FlagMono (c : Finset α → κ) (w : Flag α) : Prop := ∀ U∈w.2, c U=c w.1

instance decidableMono (c : Finset α → κ) : DecidablePred (Mono c) := fun p => by unfold Mono; infer_instance
instance decidableFlagMono (c : Finset α → κ) : DecidablePred (FlagMono c) := fun w => by unfold FlagMono; infer_instance

theorem samePairs_filter (c : Finset α → κ) (X : Finset α) (k : ℕ) :
    samePairs c X k = (barePairs X k).filter (Mono c) := by
  classical
  ext p
  simp [samePairs,barePairs,and_assoc,and_comm]

theorem neighbor_iff {c : Finset α → κ} {X T U : Finset α} (ht : T∈X.powersetCard 3) :
    U∈neighbors c X T ↔ U∈X.powersetCard 3 ∧ U≠T ∧ (T∪U).card=4 ∧ c U=c T := by
  constructor
  · intro h
    have hp := mem_samePairs.mp (mem_neighbors.mp h).2.2
    exact ⟨(mem_neighbors.mp h).1,(mem_neighbors.mp h).2.1,by simpa using hp.2.2.2,
      hp.2.2.1 U (by simp) T (by simp)⟩
  · rintro ⟨hu,hn,h4,hc⟩
    refine mem_neighbors.mpr ⟨hu,hn,mem_samePairs.mpr ⟨?_,card_pair hn.symm,?_,by simpa using h4⟩⟩
    · intro S hS
      rcases mem_insert.mp hS with h|h
      · exact h ▸ mem_powersetCard.mp ht
      · exact (mem_singleton.mp h) ▸ mem_powersetCard.mp hu
    · simp [Mono,hc]

theorem flags_filter (c : Finset α → κ) (X : Finset α) :
    flags c X = (bareFlags X).filter (FlagMono c) := by
  classical
  ext w
  simp only [mem_flags,bareFlags,mem_filter,mem_product,mem_powersetCard]
  constructor
  · rintro ⟨ht,h2,hn⟩
    have hu := fun U (hU : U∈w.2) => (neighbor_iff (mem_powersetCard.mpr ht)).mp (hn hU)
    exact ⟨⟨⟨ht,fun U hU => (hu U hU).1,h2⟩,fun U hU => ⟨(hu U hU).2.1,(hu U hU).2.2.1⟩⟩,
      fun U hU => (hu U hU).2.2.2⟩
  · rintro ⟨⟨⟨ht,hu,h2⟩,hs⟩,hc⟩
    exact ⟨ht,h2,fun U hU => (neighbor_iff (mem_powersetCard.mpr ht)).mpr
      ⟨hu hU,(hs U hU).1,(hs U hU).2,hc U hU⟩⟩

theorem rooted_filter (c : Finset α → κ) (Y : Finset α) (a : α) :
    rooted c Y a = (bareRoot Y a).filter (FlagMono c) := by
  classical
  rw [rooted,flags_filter,bareRoot]
  ext w
  simp [and_assoc,and_left_comm,and_comm]

end LinkWedges
