import PolymerGrowth

open Classical Finset OMA.S_mo_511219 AssocCuts AssocFar
namespace PolygonPolymer
noncomputable section

private def walks {n} (T : Tri n) : ℕ → Diag n → Finset (List (Diag n))
  | 0,_ => {[]}
  | k+1,x => (neighbors T x).biUnion (fun y=>(walks T k y).image (List.cons y))

private theorem cons_mem {n} (T : Tri n) {x y : Diag n} {k} {p : List (Diag n)} :
    y::p∈walks T (k+1) x ↔ y∈neighbors T x ∧ p∈walks T k y := by
  classical
  simp only [walks,mem_biUnion,mem_image,List.cons.injEq]
  constructor
  · rintro ⟨z,zn,q,qw,rfl,rfl⟩
    exact ⟨zn,qw⟩
  · rintro ⟨yn,pw⟩
    exact ⟨y,yn,p,pw,rfl,rfl⟩

private def trace {n} (x : Diag n) (p : List (Diag n)):=insert x p.toFinset

private theorem trace_cons {n} (x y : Diag n) (p : List (Diag n)) :
    trace x (y::p)=insert x (trace y p) := by simp [trace]

private theorem detour {n} (T : Tri n) (k : ℕ) (x : Diag n) (p : List (Diag n)) (walk : p∈walks T k x)
    (a : Diag n) (visit : a∈trace x p) (b : Diag n) (ab : b∈neighbors T a) (ba : a∈neighbors T b) :
    ∃q∈walks T (k+2) x,trace x q=insert b (trace x p) := by
  classical
  induction k generalizing x p with
  | zero =>
    have nil : p=[]:=mem_singleton.mp walk
    subst p
    have ax : a=x := by simpa [trace] using visit
    subst a
    exact ⟨b::x::[],(cons_mem T).mpr ⟨ab,(cons_mem T).mpr ⟨ba,walk⟩⟩,
      by simp [trace]⟩
  | succ k ih =>
    by_cases ax : a=x
    · subst a
      exact ⟨b::x::p,(cons_mem T).mpr ⟨ab,(cons_mem T).mpr ⟨ba,walk⟩⟩,
        by simp [trace]⟩
    rcases mem_biUnion.mp walk with ⟨y,yn,hp⟩
    obtain ⟨r,rw,rfl⟩:=mem_image.mp hp
    have visit' : a∈trace y r := (mem_insert.mp (trace_cons x y r ▸ visit)).resolve_left ax
    obtain ⟨q,qw,eq⟩:=ih y r rw visit'
    refine ⟨y::q,(cons_mem T).mpr ⟨yn,qw⟩,?_⟩
    rw [trace_cons,eq,trace_cons,Finset.insert_comm]

private theorem walks_card {n} (T : Tri n) (k : ℕ) (x : Diag n) (xt : x∈T.val) :
    (walks T k x).card≤4^k := by
  classical
  induction k generalizing x with
  | zero => simp [walks]
  | succ k ih =>
    rw [walks,pow_succ]
    apply (card_biUnion_le ..).trans
    calc
      _ ≤ ∑_∈neighbors T x,4^k := by
        apply sum_le_sum
        intro y yn
        exact card_image_le.trans (ih y (mem_filter.mp yn).1)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (neighbor_degree T xt)

private theorem traces_connected {n} (T : Tri n) (C : Finset (Diag n)) (sub : C⊆T.val) (con : linked T C)
    {x : Diag n} (xc : x∈C) : ∃p∈walks T (2*(C.card-1)) x, trace x p=C := by
  classical
  apply grow_connected T con xc (fun A=>∃p∈walks T (2*(A.card-1)) x,trace x p=A)
  · exact ⟨[],by simp [walks],by simp [trace]⟩
  · intro A ac xa ih a aa b hb cross
    obtain ⟨p,pw,eq⟩:=ih
    obtain ⟨bc,bn⟩:=mem_sdiff.mp hb
    obtain ⟨q,qw,qeq⟩:=detour T _ x p pw a (eq.symm ▸ aa) b
      (mem_filter.mpr ⟨sub bc,cross⟩) (mem_filter.mpr ⟨sub (ac aa),cross.symm⟩)
    have nonzero:=card_pos.mpr (show A.Nonempty from ⟨x,xa⟩)
    have sz : 2*((insert b A).card-1)=2*(A.card-1)+2 := by rw [card_insert_of_notMem bn];omega
    exact ⟨q,sz ▸ qw,qeq.trans (congrArg (insert b) eq)⟩

theorem anchored_card {n} (T : Tri n) (U : Finset (Diag n)) (sub : U⊆T.val) (x : Diag n) (t : ℕ) :
    ((anchored T U x).filter (fun C=>C.card=t)).card≤16^(t-1) := by
  classical
  by_cases xt : x∈T.val
  case neg =>
    have empty : (anchored T U x).filter (fun C=>C.card=t)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro C h
      obtain ⟨cu,xc,_⟩:=mem_filter.mp (mem_filter.mp h).1
      exact xt (sub (mem_powerset.mp cu xc))
    rw [empty,card_empty]; exact Nat.zero_le _
  have fits : (anchored T U x).filter (fun C=>C.card=t) ⊆
      (walks T (2*(t-1)) x).image (trace x) := by
    intro C hc
    obtain ⟨anc,sz⟩:=mem_filter.mp hc
    obtain ⟨cu,xc,con⟩:=mem_filter.mp anc
    obtain ⟨p,pw,eq⟩:=traces_connected T C ((mem_powerset.mp cu).trans sub) con xc
    exact mem_image.mpr ⟨p,sz ▸ pw,eq⟩
  apply (card_le_card fits).trans
  apply card_image_le.trans
  simpa only [pow_mul,show (4:ℕ)^2=16 by decide] using walks_card T (2*(t-1)) x xt

end
end PolygonPolymer
#print axioms PolygonPolymer.anchored_card
