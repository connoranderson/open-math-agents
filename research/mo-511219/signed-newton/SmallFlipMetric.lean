import LocalShellCatalog
import AllFlips

/-! Check explicit flip-neighbor lists using the known degree. A distance
certificate is needed once for each orbit of starting vertices. -/
open Finset OMA.S_mo_511219
namespace PolygonShell.Catalog
variable {n N : ℕ} (C : Catalog n N)

theorem complete_neighbors (hn : 2≤n) (ng : Fin N → Finset (Fin N))
    (size : ∀i,(ng i).card=n-3)
    (legal : ∀i,∀j∈ng i,(C.row i\C.row j).card=1) (i j : Fin N) :
    (assoc n).Adj (C.vertex i) (C.vertex j) ↔ j∈ng i := by
  classical
  let actual := univ.filter (fun j : Fin N => (assoc n).Adj (C.vertex i) (C.vertex j))
  have sub : ng i⊆actual := fun j hj=>mem_filter.mpr ⟨mem_univ _,(C.adj_iff hn i j).mpr (legal i j hj)⟩
  have card : actual.card=n-3 := by
    have count :=  C.count_at (P:=fun V=>(assoc n).Adj (C.vertex i) V)
      (fun j=>(assoc n).Adj (C.vertex i) (C.vertex j)) (fun _=>Iff.rfl)
    exact count.symm.trans (AssocMarked.neighbors_count hn _)
  have eq := eq_of_subset_of_card_le sub (by rw [size,card])
  rw [eq]
  simp [actual]

theorem single_metric (ng : Fin N→Finset (Fin N))
    (edges : ∀i j,(assoc n).Adj (C.vertex i) (C.vertex j) ↔ j∈ng i)
    (r : Fin N) (D : Fin N→ℕ) (zero : D r=0)
    (lip : ∀i,∀j∈ng i,D j≤D i+1)
    (desc : ∀i,i≠r → ∃j∈ng i,D j<D i) (i : Fin N) :
    (assoc n).Reachable (C.vertex r) (C.vertex i) ∧ (assoc n).dist (C.vertex r) (C.vertex i)=D i := by
  let p (V : Tri n) : ℤ := D (C.equiv.symm V)
  have pe (j : Fin N) : p (C.vertex j)=(D j:ℤ) := by
    change (D (C.equiv.symm (C.equiv j)):ℤ)=_
    simp
  have h := EarDistance.certify (assoc n) (C.vertex r) p (fun V=>Int.natCast_nonneg _)
    (by rw [pe,zero]; rfl)
    (by
      intro U V edge
      obtain ⟨u,rfl⟩:=C.vertex_bijective.2 U
      obtain ⟨v,rfl⟩:=C.vertex_bijective.2 V
      rw [pe,pe]
      exact_mod_cast lip u v ((edges u v).mp edge))
    (by
      intro U ne
      obtain ⟨u,rfl⟩:=C.vertex_bijective.2 U
      obtain ⟨v,adj,closer⟩:=desc u (fun eq=>ne (congrArg C.vertex eq))
      exact ⟨C.vertex v,(edges _ _).mpr adj,by rw [pe,pe];exact_mod_cast closer⟩)
    (C.vertex i)
  exact ⟨h.1,by exact_mod_cast h.2.trans (pe i)⟩

theorem shell_at (r : Fin N) (D : Fin N→ℕ)
    (metric : ∀i,(assoc n).Reachable (C.vertex r) (C.vertex i) ∧ (assoc n).dist (C.vertex r) (C.vertex i)=D i)
    (k : ℕ) : s n (C.vertex r) k=(univ.filter (fun i=>D i=k)).card := by
  apply C.count_at
  intro i
  exact ⟨fun h=>(metric i).2.symm.trans h.2,fun eq=>⟨(metric i).1,(metric i).2.trans eq⟩⟩

theorem shell_permute (ng : Fin N→Finset (Fin N))
    (edges : ∀i j,(assoc n).Adj (C.vertex i) (C.vertex j) ↔ j∈ng i)
    (e : Equiv.Perm (Fin N)) (keep : ∀i, (ng i).map e.toEmbedding=ng (e i))
    (i : Fin N) (k : ℕ) : s n (C.vertex (e i)) k=s n (C.vertex i) k := by
  let f := (C.equiv.symm.trans e).trans C.equiv
  have act (j : Fin N) : f (C.vertex j)=C.vertex (e j) := by
    change C.equiv (e (C.equiv.symm (C.equiv j)))=C.equiv (e j)
    simp
  let iso : (assoc n) ≃g (assoc n) := {
    toEquiv := f
    map_rel_iff' := by
      intro U V
      obtain ⟨u,rfl⟩:=C.vertex_bijective.2 U
      obtain ⟨v,rfl⟩:=C.vertex_bijective.2 V
      rw [act,act,edges,edges,←keep]
      exact mem_map' e.toEmbedding }
  have h:=NearShell.invariant iso (C.vertex i) k
  change s n (f (C.vertex i)) k=_ at h
  rwa [act] at h
end PolygonShell.Catalog
#print axioms PolygonShell.Catalog.single_metric
#print axioms PolygonShell.Catalog.shell_permute
