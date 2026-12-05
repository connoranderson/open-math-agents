import FanEnumeration
import ShellFibers
import RankThreeIncidence

open Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace PolygonShell

instance diagDec {n : ℕ} (d : Diag n) : Decidable (IsDiag n d) := by unfold IsDiag;infer_instance
instance crossDec {n : ℕ} (d e : Diag n) : Decidable (Crosses d e) := by unfold Crosses;infer_instance

def valid {n : ℕ} (L S : Finset (Diag n)) :=
  S ⊆ L ∧ (∀ d∈S, ∀ e∈S, ¬Crosses d e) ∧ ∀ d∈L, d∉S → ∃ e∈S, Crosses d e
instance {n : ℕ} (L S : Finset (Diag n)) : Decidable (valid L S) := by unfold valid;infer_instance

structure Catalog (n N : ℕ) where
  row : Fin N → Finset (Diag n)
  tri : ∀ i, IsTriangulation n (row i)
  separate : Function.Injective row
  size_eq : N=Nat.card (Tri n)

namespace Catalog
variable {n N : ℕ} (C : Catalog n N)
def vertex (i : Fin N) : Tri n := ⟨C.row i,C.tri i⟩

theorem from_test {L S : Finset (Diag n)} (legal : ∀ d, d∈L ↔ IsDiag n d)
    (h : valid L S) : IsTriangulation n S :=
  ⟨fun d hd=>(legal d).mp (h.1 hd),h.2.1,fun d hd=>h.2.2 d ((legal d).mpr hd)⟩

theorem vertex_bijective : Function.Bijective C.vertex := by
  classical
  let : Finite (Tri n) := by unfold Tri;infer_instance
  have hi : Function.Injective C.vertex := fun _ _ e=>C.separate (congrArg Subtype.val e)
  refine ⟨hi,?_⟩
  have card : (Set.range C.vertex).ncard=(Set.univ : Set (Tri n)).ncard := by
    rw [Set.ncard_range_of_injective hi,Set.ncard_univ,Nat.card_fin,C.size_eq]
  exact Set.range_eq_univ.mp (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) card.ge)

noncomputable def equiv := Equiv.ofBijective C.vertex C.vertex_bijective

theorem adj_iff (hn : 2≤n) (i j : Fin N) : (assoc n).Adj (C.vertex i) (C.vertex j) ↔
    (C.row i \ C.row j).card=1 := by
  refine ⟨AssocMarked.deleted_of_adj hn,fun h=>?_⟩
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨fun eq=>?_,Or.inl h⟩
  have vals:=congrArg Subtype.val eq
  change C.row i=C.row j at vals
  simp [vals] at h

theorem calculate_dist (hn : 2≤n) (D : Fin N → Fin N → ℕ)
    (zero : ∀i,D i i=0)
    (lip : ∀i j l,(C.row j \ C.row l).card=1 → D i l≤D i j+1)
    (desc : ∀i j,i≠j → ∃l,(C.row j \ C.row l).card=1 ∧ D i l<D i j)
    (i j : Fin N) : (assoc n).Reachable (C.vertex i) (C.vertex j) ∧
    (assoc n).dist (C.vertex i) (C.vertex j)=D i j := by
  classical
  let p (T : Tri n) : ℤ := D i (C.equiv.symm T)
  have pe (x : Fin N) : p (C.vertex x)=(D i x : ℤ) := by
    change (D i (C.equiv.symm (C.equiv x)) : ℤ)=_
    simp
  have res := EarDistance.certify (assoc n) (C.vertex i) p
    (fun _=>Int.natCast_nonneg _) (by rw [pe,zero];rfl)
    (by
      intro x y h
      obtain ⟨x,rfl⟩:=C.vertex_bijective.2 x
      obtain ⟨y,rfl⟩:=C.vertex_bijective.2 y
      rw [pe,pe]
      exact_mod_cast lip i x y ((C.adj_iff hn x y).mp h))
    (by
      intro x ne
      obtain ⟨x,rfl⟩:=C.vertex_bijective.2 x
      obtain ⟨y,h,lt⟩:=desc i x (fun e=>ne (congrArg C.vertex e.symm))
      exact ⟨C.vertex y,(C.adj_iff hn x y).mpr h,by rw [pe,pe];exact_mod_cast lt⟩)
    (C.vertex j)
  refine ⟨res.1,?_⟩
  exact_mod_cast res.2.trans (pe j)

theorem count_at {P : Tri n → Prop} (q : Fin N → Prop) [DecidablePred q]
    (iff : ∀ i,P (C.vertex i) ↔ q i) :
    Set.ncard {T : Tri n | P T}=(univ.filter q).card := by
  classical
  rw [←Set.ncard_coe_finset]
  apply Eq.symm
  apply Set.ncard_congr (fun i _=>C.vertex i)
  · intro i h;exact (iff i).mpr (mem_filter.mp h).2
  · intro a _ b _ h;exact C.vertex_bijective.1 h
  · intro T h;obtain ⟨i,rfl⟩:=C.vertex_bijective.2 T
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(iff i).mp h⟩,rfl⟩
end Catalog
end PolygonShell
