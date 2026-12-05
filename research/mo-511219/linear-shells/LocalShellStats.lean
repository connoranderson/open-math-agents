import LocalShellCatalog
import ResidualConvolution

open Finset OMA.S_mo_511219 EarDistance AssocCuts AssocMarked AssocFar
namespace PolygonShell
attribute [-instance] crossDec

noncomputable def h {n : ℕ} (T : Tri n) (R : Finset (Diag n)) : ℕ :=
  RankThree.count (conflictPairs T) R

noncomputable def matching {n : ℕ} (T : Tri n) (R : Finset (Diag n)) : ℕ :=
  (((conflictPairs T).powersetCard 2).filter (fun P=>P.biUnion id=R)).card

noncomputable def tripleCorrection {n : ℕ} (T : Tri n) (R : Finset (Diag n)) : ℤ :=
  (residual T R 3 : ℤ)-1-h T R

noncomputable def totalCorrection {n : ℕ} (T : Tri n) (R : Finset (Diag n)) : ℤ :=
  ∑S∈R.powersetCard 3, if 2≤h T S then tripleCorrection T S else 0

structure Chart (n N M : ℕ) extends Catalog n N where
  face : Fin M → Finset (Diag n)
  inj : Function.Injective face
  center : Fin N → Fin M
  at_center : ∀i,row i=face (center i)
  lost : Fin N → Fin N → Fin M
  diff : ∀i j,row i \ row j=face (lost i j)
  D : Fin N → Fin N → ℕ
  verified : ∀i j,(assoc n).Reachable (toCatalog.vertex i) (toCatalog.vertex j) ∧
    (assoc n).dist (toCatalog.vertex i) (toCatalog.vertex j)=D i j
  pairs : Fin N → Finset (Fin M)
  all_pairs : ∀i,(row i).powersetCard 2=(pairs i).image face
  edges : Fin N → Finset (Fin M)
  correct : ∀i, edges i=(pairs i).filter (fun u=>(univ.filter (fun j=>lost i j=u)).card=2)
  triples : Fin N → Finset (Fin M)
  all_triples : ∀i,(row i).powersetCard 3=(triples i).image face

namespace Chart
variable {n N M : ℕ} (A : Chart n N M)

def count (i : Fin N) (u : Fin M) (k : ℕ) : ℕ :=
  (univ.filter (fun j=>A.lost i j=u ∧ A.D i j=k)).card

theorem residual_eq (i : Fin N) (u : Fin M) (k : ℕ) :
    residual (A.vertex i) (A.face u) k=A.count i u k := by
  apply A.toCatalog.count_at
  intro j
  obtain ⟨reach,d⟩:=A.verified i j
  change ((assoc n).Reachable _ _ ∧ (assoc n).dist _ _=k) ∧ A.row i \ A.row j=A.face u ↔ _
  rw [d,A.diff,A.inj.eq_iff]
  tauto

theorem edges_eq (hn : 2≤n) (i : Fin N) :
    conflictPairs (A.vertex i)=(A.edges i).image A.face := by
  classical
  ext S
  have sub : conflictPairs (A.vertex i) ⊆ (A.row i).powersetCard 2 := fun _ h=>(mem_filter.mp h).1
  rw [A.correct]
  by_cases hs : S∈(A.row i).powersetCard 2
  · obtain ⟨u,hu,rfl⟩:=mem_image.mp (A.all_pairs i ▸ hs)
    obtain ⟨small,card⟩:=mem_powersetCard.mp hs
    obtain ⟨a,b,ne,ab⟩:=card_eq_two.mp card
    have ha : a∈(A.vertex i).val:=small (ab ▸ mem_insert_self ..)
    have hb : b∈(A.vertex i).val:=small (ab ▸ mem_insert_of_mem (mem_singleton_self b))
    have ct : Set.ncard {V : Tri n | (A.vertex i).val \ V.val=A.face u}=
        (univ.filter (fun j=>A.lost i j=u)).card := by
      apply A.toCatalog.count_at
      intro j
      change A.row i \ A.row j=A.face u ↔ _
      rw [A.diff,A.inj.eq_iff]
    rw [ab,pair_fiber hn ha hb ne] at ct
    have im (s : Finset (Fin M)) : A.face u ∈ s.image A.face ↔ u ∈ s := by
      constructor
      · intro hm; obtain ⟨v,hv,eq⟩:=mem_image.mp hm;exact A.inj eq ▸ hv
      · exact mem_image_of_mem _
    rw [im,mem_filter,and_iff_right hu,ab,pair_conflict_iff ha hb ne]
    rw [←ct]
    by_cases hit : Crosses (replacement (A.vertex i) a) (replacement (A.vertex i) b) <;> simp [hit]
  · have out : S∉conflictPairs (A.vertex i):=fun h=>hs (sub h)
    simp only [out,false_iff]
    rintro h
    obtain ⟨u,hu,rfl⟩:=mem_image.mp h
    exact hs (A.all_pairs i ▸ mem_image_of_mem _ (mem_filter.mp hu).1)

def edgeCount (i : Fin N) (u : Fin M) :=
  (((A.edges i).image A.face).filter (·⊆A.face u)).card
def matchingCount (i : Fin N) (u : Fin M) :=
  ((((A.edges i).image A.face).powersetCard 2).filter (fun P=>P.biUnion id=A.face u)).card
def correctionSum (i : Fin N) : ℤ :=
  ∑u∈A.triples i, if 2≤A.edgeCount i u then (A.count i u 3 : ℤ)-1-A.edgeCount i u else 0

theorem h_eq (hn : 2≤n) (i : Fin N) (u : Fin M) :
    h (A.vertex i) (A.face u)=A.edgeCount i u := by
  simp only [h,RankThree.count,A.edges_eq hn,edgeCount]

theorem matching_eq (hn : 2≤n) (i : Fin N) (u : Fin M) :
    matching (A.vertex i) (A.face u)=A.matchingCount i u := by
  simp only [matching,A.edges_eq hn,matchingCount]

theorem correction_eq (hn : 2≤n) (i : Fin N) :
    totalCorrection (A.vertex i) (A.row i)=A.correctionSum i := by
  classical
  rw [totalCorrection,A.all_triples,Finset.sum_image (fun a _ b _ eq=>A.inj eq)]
  simp only [tripleCorrection,A.h_eq hn,A.residual_eq,correctionSum]

end Chart
attribute [instance] crossDec
end PolygonShell
