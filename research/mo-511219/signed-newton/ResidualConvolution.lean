import CutDistance
import FaceSupport

open Classical Finset OMA.S_mo_511219
namespace AssocCuts

private instance (n : ℕ) : Finite (Tri n) := by unfold Tri;infer_instance

def residualProp {n : ℕ} (T : Tri n) (S : Finset (Diag n)) (k : ℕ) (V : Tri n) :=
  ((assoc n).Reachable T V ∧ (assoc n).dist T V=k) ∧ T.val\V.val=S

noncomputable def residual {n : ℕ} (T : Tri n) (S : Finset (Diag n)) (k : ℕ) :=
  Set.ncard {V : Tri n | residualProp T S k V}

namespace Cut
variable {n : ℕ} (C : Cut n)

theorem reach_cut (A A' : Tri C.iSize) (B B' : Tri C.oSize) :
    (assoc n).Reachable (C.frame.equiv (A,B)).1 (C.frame.equiv (A',B')).1 ↔
      (assoc C.iSize).Reachable A A' ∧ (assoc C.oSize).Reachable B B' := by
  simp only [←SimpleGraph.edist_ne_top_iff_reachable,C.edist_cut,ne_eq,ENat.add_eq_top,not_or]

private abbrev Cell {m : ℕ} (A : Tri m) (R : Finset (Diag m)) (k : ℕ) :=
  {x : Tri m // residualProp A R k x}

private noncomputable def cellMap (A : Tri C.iSize) (B : Tri C.oSize) (S : Finset (Diag C.iSize)) (R : Finset (Diag C.oSize))
    (hs : S⊆A.val) (hr : R⊆B.val) (k : ℕ)
    (p : Σ i : Fin (k+1), Cell A S i.val × Cell B R (k-i.val)) :
    Cell (C.frame.equiv (A,B)).1 (C.frame.lifted S R) k := by
  obtain ⟨i,⟨x,hx⟩,⟨y,hy⟩⟩:=p
  refine ⟨(C.frame.equiv (x,y)).1,⟨(C.reach_cut ..).mpr ⟨hx.1.1,hy.1.1⟩,?_⟩,
    (C.frame.lost_iff A x B y hs hr).mpr ⟨hx.2,hy.2⟩⟩
  rw [C.dist_cut A x B y hx.1.1 hy.1.1,hx.1.2,hy.1.2]
  omega

private theorem cellMap_bij (A : Tri C.iSize) (B : Tri C.oSize) (S : Finset (Diag C.iSize)) (R : Finset (Diag C.oSize))
    (hs : S⊆A.val) (hr : R⊆B.val) (k : ℕ) : Function.Bijective (C.cellMap A B S R hs hr k) := by
  constructor
  · rintro ⟨⟨i,hi⟩,⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨j,hj⟩,⟨x',hx'⟩,⟨y',hy'⟩⟩ eq
    have vals : (C.frame.equiv (x,y)).1=(C.frame.equiv (x',y')).1 := congrArg (fun z : Cell (C.frame.equiv (A,B)).1 (C.frame.lifted S R) k => z.val) eq
    have ea : C.frame.equiv (x,y)=C.frame.equiv (x',y') := Subtype.ext vals
    have pair:=C.frame.equiv.injective ea
    obtain rfl : x=x' := congrArg Prod.fst pair
    obtain rfl : y=y' := congrArg Prod.snd pair
    obtain rfl : i=j := hx.1.2.symm.trans hx'.1.2
    rfl
  · rintro ⟨v,hv⟩
    let w : {T : Tri n // C.frame.walls⊆T.val} := ⟨v,C.frame.keeps_walls hs hr v hv.2⟩
    obtain ⟨⟨x,y⟩,ew⟩:=C.frame.equiv.surjective w
    have eq : (C.frame.equiv (x,y)).1=v := congrArg Subtype.val ew
    have h : residualProp (C.frame.equiv (A,B)).1 (C.frame.lifted S R) k (C.frame.equiv (x,y)).1 := eq ▸ hv
    obtain ⟨ra,rb⟩ := (C.reach_cut A x B y).mp h.1.1
    have sum:= (C.dist_cut A x B y ra rb).symm.trans h.1.2
    obtain ⟨pa,pb⟩:= (C.frame.lost_iff A x B y hs hr).mp h.2
    let i : Fin (k+1):=⟨(assoc C.iSize).dist A x,by omega⟩
    exact ⟨⟨i,⟨x,⟨ra,rfl⟩,pa⟩,⟨y,⟨rb,by dsimp [i];omega⟩,pb⟩⟩,Subtype.ext eq⟩

/-- The exact missing-diagonal shell profile is the convolution of those
of the components obtained by cutting a common chord. -/
theorem residual_convolution (A : Tri C.iSize) (B : Tri C.oSize)
    (S : Finset (Diag C.iSize)) (R : Finset (Diag C.oSize)) (hs : S⊆A.val) (hr : R⊆B.val) (k : ℕ) :
    residual (C.frame.equiv (A,B)).1 (C.frame.lifted S R) k =
    ∑i∈range (k+1),residual A S i*residual B R (k-i) := by
  classical
  let e:=Equiv.ofBijective _ (C.cellMap_bij A B S R hs hr k)
  change Nat.card (Cell _ _ k)=_
  rw [←Nat.card_congr e,Nat.card_sigma,←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _=>Nat.card_prod _ _)

end Cut
end AssocCuts
#print axioms AssocCuts.Cut.residual_convolution
