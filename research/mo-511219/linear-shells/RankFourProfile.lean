import ResidualPieces
import HexagonShellTable
import HeptagonShellTable
import SmallShellProfiles

open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.RankFour

/-- Pairs of counts at distance r and r+1 for a missing set of size r. -/
def allowed : ℕ → Finset (ℕ × ℕ)
  | 0 | 1 => {(1,0)}
  | 2 => {(1,0),(2,0)}
  | 3 => {(1,0),(2,0),(3,1),(4,1),(5,0)}
  | 4 => {(1,0),(2,0),(4,0),(3,1),(4,1),(5,0),(14,0),(10,4),(8,6),(7,4)}
  | _ => ∅

private noncomputable def line (r : ℕ) (p : ℕ×ℕ) : PowerSeries ℕ :=
  PowerSeries.C p.1 * PowerSeries.X^r + PowerSeries.C p.2 * PowerSeries.X^(r+1)

private theorem coeff_line (r k : ℕ) (p : ℕ×ℕ) :
    PowerSeries.coeff k (line r p)=(if k=r then p.1 else 0)+(if k=r+1 then p.2 else 0) := by
  simp only [line,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

private theorem closure : ∀r s : Fin 5, r.val+s.val≤4 →
    ∀p ∈ allowed r.val, ∀q ∈ allowed s.val,
      p.2*q.2=0 ∧ (p.1*q.1,p.1*q.2+p.2*q.1)∈allowed (r.val+s.val) := by decide

private theorem line_mul (r s : ℕ) (p q : ℕ×ℕ) (zero : p.2*q.2=0) :
    line r p*line s q=line (r+s) (p.1*q.1,p.1*q.2+p.2*q.1) := by
  unfold line
  simp only [map_add,map_mul,pow_add,pow_one]
  have z : PowerSeries.C p.2 * PowerSeries.C q.2=0 := by rw [←map_mul,zero,map_zero]
  calc
    _ = (PowerSeries.C p.1 * PowerSeries.C q.1) * (PowerSeries.X^r*PowerSeries.X^s) +
       (PowerSeries.C p.1*PowerSeries.C q.2+PowerSeries.C p.2*PowerSeries.C q.1)*
       (PowerSeries.X^r*PowerSeries.X^s*PowerSeries.X) +
       (PowerSeries.C p.2*PowerSeries.C q.2)*(PowerSeries.X^r*PowerSeries.X^s*PowerSeries.X^2) := by ring
    _ = _ := by rw [z];ring

private theorem atomic (p : Piece) (pos : 0<p.rank) (size : p.size=p.rank+3) (bound : p.rank≤4) :
    ∃x∈allowed p.rank, p.disjointProfile=line p.rank x := by
  rcases p with ⟨m,T⟩
  set r:=T.val.card with eqr
  change 0<r at pos
  change m=r+3 at size
  change r≤4 at bound
  change ∃x∈allowed r, AssocCuts.profile T T.val=line r x
  have eq (x : ℕ×ℕ) (exactCount : ∀k,residual T T.val k=(if k=r then x.1 else 0)+(if k=r+1 then x.2 else 0)) :
      AssocCuts.profile T T.val=line r x := by
    apply PowerSeries.ext
    intro k
    rw [AssocCuts.profile,PowerSeries.coeff_mk,coeff_line,exactCount]
  interval_cases r
  · subst m
    exact ⟨(1,0),by decide,eq _ (fun k=>by simp [quadrilateral,add_zero])⟩
  · subst m
    exact ⟨(2,0),by decide,eq _ (fun k=>by simp [pentagon,add_zero])⟩
  · subst m
    refine ⟨(residual T T.val 3,residual T T.val 4),?_,eq _ ?_⟩
    · rcases Hexagon.rows T with e|e|e
      all_goals
        simp only [Hexagon.profile,Prod.mk.injEq] at e
        rw [e.2.1,e.2.2]
        decide
    · intro k
      by_cases k3 : k=3
      · subst k;simp
      by_cases k4 : k=4
      · subst k;simp
      simp [k3,k4,Hexagon.supported T k k3 k4]
  · subst m
    refine ⟨(residual T T.val 4,residual T T.val 5),?_,eq _ ?_⟩
    · rcases Heptagon.rows T with e|e|e|e
      all_goals
        simp only [Heptagon.profile,Prod.mk.injEq] at e
        rw [e.2.1,e.2.2.1]
        decide
    · intro k
      by_cases k4 : k=4
      · subst k;simp
      by_cases k5 : k=5
      · subst k;simp
      simp [k4,k5,Heptagon.supported T k k4 k5]

private theorem list_profiles (ps : List Piece) (bounded : (ps.map Piece.rank).sum≤4)
    (good : ∀p∈ps, 0<p.rank ∧ p.size=p.rank+3) :
    ∃v∈allowed (ps.map Piece.rank).sum,(ps.map Piece.disjointProfile).prod=line (ps.map Piece.rank).sum v := by
  induction ps with
  | nil => exact ⟨(1,0),by decide,by simp [line]⟩
  | cons p ps ih =>
    let r:=p.rank
    let s:=(ps.map Piece.rank).sum
    change r+s≤4 at bounded
    have gp:=good p (List.mem_cons_self ..)
    obtain ⟨x,hx,px⟩:=atomic p gp.1 gp.2 (by change r≤4;omega)
    obtain ⟨y,hy,py⟩:=ih (by change s≤4;omega) (fun z h=>good z (List.mem_cons_of_mem _ h))
    obtain ⟨zero,ok⟩:=closure ⟨r,by omega⟩ ⟨s,by omega⟩ bounded x hx y hy
    refine ⟨_,ok,?_⟩
    change p.disjointProfile*(ps.map Piece.disjointProfile).prod=line (r+s) _
    rw [px,py]
    exact line_mul r s x y zero

/-- The complete list of possible two-term profiles, for all
missing sets of up to four diagonals in polygons of arbitrary size. -/
theorem tables {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (small : S.card≤4) :
    ∃v∈allowed S.card, ∀k,
      residual T S k=(if k=S.card then v.1 else 0)+(if k=S.card+1 then v.2 else 0) := by
  obtain ⟨ps,good,rank,prod⟩:=resolve_profile n hn T S sub
  obtain ⟨v,hv,eq⟩:=list_profiles ps (rank ▸ small) good
  rw [rank] at hv eq
  refine ⟨v,hv,fun k=>?_⟩
  have e:=congrArg (fun P : PowerSeries ℕ=>PowerSeries.coeff k P) (prod.trans eq)
  simpa only [AssocCuts.profile,PowerSeries.coeff_mk,coeff_line] using e

end PolygonShell.RankFour
#print axioms PolygonShell.RankFour.tables
