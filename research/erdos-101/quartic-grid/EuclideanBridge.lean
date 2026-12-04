import ExplicitGrid
import FormalConjectures.ErdosProblems.«101»

/-! Identifying quartic graph incidences with the Euclidean-plane definitions in
the pinned statement of Erdős 101. -/

namespace Erdos101Quartic
open Finset EuclideanGeometry
open scoped EuclideanGeometry Polynomial

private noncomputable def pt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]

private noncomputable def graphPoint (A B C D : ℝ) (x : ℕ) : ℝ² :=
  pt x (polynomial4 A B C D x)

noncomputable def quarticGrid (A B C D : ℝ) (X : Finset ℕ) : Set ℝ² :=
  graphPoint A B C D '' (X:Set ℕ)

private lemma injGraph (A B C D : ℝ) : Function.Injective (graphPoint A B C D) := by
  intro i j e
  exact_mod_cast (show (i:ℝ)=j from congrArg (fun p : ℝ² => p 0) e)

private noncomputable def affineLine (l : Line) : AffineSubspace ℝ ℝ² :=
  line[ℝ,pt 0 l.2,pt 1 (l.1+l.2)]

private lemma mem_affineLine (p : ℝ²) (l : Line) : p∈affineLine l ↔ p 1=l.1*p 0+l.2 := by
  change p∈line[ℝ,pt 0 l.2,pt 1 (l.1+l.2)] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r,h⟩
    have x := congrArg (fun q : ℝ² => q 0) h
    have y := congrArg (fun q : ℝ² => q 1) h
    change r*(1-0)+0=p 0 at x
    change r*((l.1+l.2)-l.2)+l.2=p 1 at y
    rw [←x,←y]
    ring
  · intro h
    refine ⟨p 0,?_⟩
    ext i
    fin_cases i
    · change (p 0)*(1-0)+0=p 0
      ring
    · change (p 0)*((l.1+l.2)-l.2)+l.2=p 1
      rw [h]
      ring

private lemma affineLine_inj : Function.Injective affineLine := by
  intro l m h
  have h0 := left_mem_affineSpan_pair ℝ (pt 0 l.2) (pt 1 (l.1+l.2))
  have h1 := right_mem_affineSpan_pair ℝ (pt 0 l.2) (pt 1 (l.1+l.2))
  change _∈affineLine l at h0 h1
  rw [h,mem_affineLine] at h0 h1
  change l.2=m.1*0+m.2 at h0
  change l.1+l.2=m.1*1+m.2 at h1
  exact Prod.ext (by linarith) (by linarith)

private lemma intersection (A B C D : ℝ) (X : Finset ℕ) (l : Line) :
    ((affineLine l : Set ℝ²) ∩ quarticGrid A B C D X).ncard = (hits A B C D X l).card := by
  have eq : (affineLine l : Set ℝ²) ∩ quarticGrid A B C D X =
      graphPoint A B C D '' (hits A B C D X l : Set ℕ) := by
    ext p
    constructor
    · rintro ⟨hm,x,hx,rfl⟩
      exact ⟨x,mem_filter.mpr ⟨hx,(mem_affineLine _ _).mp hm⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact ⟨(mem_affineLine _ _).mpr he,x,hx,rfl⟩
  rw [eq,Set.ncard_image_of_injective _ (injGraph A B C D),Set.ncard_coe_finset]

private lemma hit_bound (A B C D : ℝ) (X : Finset ℕ) (l : Line) : (hits A B C D X l).card≤4 := by
  classical
  let F : ℝ[X] := Polynomial.X^4+Polynomial.C A*Polynomial.X^3+Polynomial.C B*Polynomial.X^2+
    Polynomial.C (C-l.1)*Polynomial.X+Polynomial.C (D-l.2)
  have hd : F.natDegree=4 := by dsimp [F]; compute_degree!
  have nz : F≠0 := by intro h; simp [h] at hd
  let Z := (hits A B C D X l).image (Nat.cast : ℕ→ℝ)
  have sub : Z.val ⊆ F.roots := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show z∈Z from hz)
    apply (Polynomial.mem_roots nz).mpr
    have he := (mem_filter.mp hi).2
    change polynomial4 A B C D i=l.1*i+l.2 at he
    simp only [F,Polynomial.IsRoot,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    dsimp [polynomial4] at he
    linarith only [he]
  have count := Polynomial.card_le_degree_of_subset_roots sub
  simpa only [Z,card_image_of_injective _ Nat.cast_injective,hd] using count

private lemma span_graph {A B C D : ℝ} {X : Finset ℕ} {p q : ℝ²}
    (hp : p∈quarticGrid A B C D X) (hq : q∈quarticGrid A B C D X) (hne : p≠q) :
    ∃ l : Line, line[ℝ,p,q]=affineLine l := by
  obtain ⟨i,_,rfl⟩ := hp
  obtain ⟨j,_,rfl⟩ := hq
  have hij : i≠j := fun h => hne (congrArg _ h)
  let g := polynomial4 A B C D
  let slope := (g j-g i)/((j:ℝ)-i)
  let l : Line := (slope,g i-slope*i)
  have hden : (j:ℝ)-i≠0 := sub_ne_zero.mpr (by exact_mod_cast hij.symm)
  refine ⟨l, affineSpan_pair_eq_of_mem_of_mem_of_ne (p₃:=pt 0 l.2) (p₄:=pt 1 (l.1+l.2)) ?_ ?_ hne⟩
  · apply (mem_affineLine _ l).mpr
    change g i=slope*i+(g i-slope*i)
    ring
  · apply (mem_affineLine _ l).mpr
    change g j=slope*j+(g i-slope*i)
    dsimp [slope]
    field_simp
    ring

theorem quarticGrid_no_five (A B C D : ℝ) (X : Finset ℕ) :
    NonCollinearFor 5 (quarticGrid A B C D X) := by
  intro T hT hf hc col
  obtain ⟨p,hp,q,hq,hne⟩ := (Set.one_lt_ncard hf).mp (show 1<T.ncard by omega)
  obtain ⟨l,hl⟩ := span_graph (hT hp) (hT hq) hne
  have sub : T ⊆ ((affineLine l : Set ℝ²) ∩ quarticGrid A B C D X) := by
    intro u hu
    exact ⟨hl ▸ col.mem_affineSpan_of_mem_of_ne hp hq hu hne,hT hu⟩
  have fin : (quarticGrid A B C D X).Finite := X.finite_toSet.image _
  have bound := Set.ncard_le_ncard sub (fin.inter_of_right _)
  rw [hc,intersection] at bound
  have bound4 := hit_bound A B C D X l
  omega

private lemma finite_rich (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite ∧ (linesWithPointsFor k S).ncard≤ S.ncard^2 := by
  let pairLine (t : ℝ²×ℝ²) := line[ℝ,t.1,t.2]
  have sub : linesWithPointsFor k S ⊆ pairLine '' (S ×ˢ S) := by
    rintro u ⟨⟨p,hp,q,hq,_,rfl⟩,_⟩
    exact ⟨(p,q),⟨hp,hq⟩,rfl⟩
  have fin := (hS.prod hS).image pairLine
  refine ⟨fin.subset sub,(Set.ncard_le_ncard sub fin).trans ?_⟩
  simpa [Set.ncard_prod,pow_two] using Set.ncard_image_le (f:=pairLine) (hS.prod hS)

private lemma rich_member {A B C D : ℝ} {X : Finset ℕ} {l : Line}
    (h : (hits A B C D X l).card=4) : affineLine l∈linesWithPointsFor 4 (quarticGrid A B C D X) := by
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (show 1<(hits A B C D X l).card by omega)
  obtain ⟨hiX,hei⟩ := mem_filter.mp hi
  obtain ⟨hjX,hej⟩ := mem_filter.mp hj
  refine ⟨⟨_,⟨i,hiX,rfl⟩,_,⟨j,hjX,rfl⟩,(injGraph A B C D).ne hne,?_⟩,(intersection _ _ _ _ _ _).trans h⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ((mem_affineLine _ l).mpr hei)
    ((mem_affineLine _ l).mpr hej) ((injGraph A B C D).ne hne)

theorem quarticGrid_upper (A B C D : ℝ) (X : Finset ℕ) (H : ℕ) (hX : ∀ i∈X,i≤H) :
    4*(linesWithPointsFor 4 (quarticGrid A B C D X)).ncard ≤ X.card*divisorMax (H^2) := by
  classical
  let S := quarticGrid A B C D X
  let R := linesWithPointsFor 4 S
  have hR : R.Finite := (finite_rich 4 (X.finite_toSet.image _)).1
  have param (u : R) : ∃ l : Line, u.val=affineLine l := by
    obtain ⟨⟨p,hp,q,hq,hne,hu⟩,_⟩ := u.property
    exact hu ▸ span_graph hp hq hne
  choose slope eq using param
  have inj : Function.Injective slope := fun u v h => Subtype.ext ((eq u).trans ((congrArg affineLine h).trans (eq v).symm))
  let _ : Fintype R := hR.fintype
  let L := (univ : Finset R).image slope
  have rich (l : Line) (hl : l∈L) : 4≤(hits A B C D X l).card := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hl
    have card := u.property.2
    rw [eq u] at card
    rw [← intersection A B C D X]
    exact card.ge
  have h := rich_lines_upper A B C D X H L hX rich
  change 4*R.ncard≤_
  simpa only [L,card_image_of_injective _ inj,Finset.card_univ,Set.fintypeCard_eq_ncard] using h

/-- The same integer-power estimate for the actual four-rich Euclidean lines. -/
theorem quarticGrid_power_upper (A B C D : ℝ) (X : Finset ℕ) (H s : ℕ)
    (hX : ∀ i∈X,i≤H) (hs : 0<s) :
    (4*(linesWithPointsFor 4 (quarticGrid A B C D X)).ncard)^s ≤
      X.card^s*growthConstant s*H^2 := by
  calc
    _ ≤ (X.card*divisorMax (H^2))^s := Nat.pow_le_pow_left (quarticGrid_upper _ _ _ _ _ _ hX) _
    _ = X.card^s*(divisorMax (H^2))^s := mul_pow _ _ _
    _ ≤ X.card^s*(growthConstant s*H^2) := Nat.mul_le_mul_left _ (divisorMax_growth _ s hs)
    _ = _ := by ac_rfl

/-- The explicit gain is attained on a graph with consecutive integer first coordinates. -/
theorem quarticGrid_lower (n : ℕ) (hn : 128≤n) :
    ∃ A B : ℝ, (n:ℝ)*(Real.log (Real.log (n:ℝ))-Real.log 4) ≤
      24576*((linesWithPointsFor 4 (quarticGrid A B 0 0 (range n))).ncard:ℝ) := by
  obtain ⟨A,B,L,bound,rich⟩ := grid_loglog_explicit n hn
  let S := quarticGrid A B 0 0 (range n)
  have fin : S.Finite := (range n).finite_toSet.image _
  have sub : affineLine '' (L : Set Line) ⊆ linesWithPointsFor 4 S := by
    rintro u ⟨l,hl,rfl⟩
    exact rich_member (rich l hl)
  have cmp := Set.ncard_le_ncard sub (finite_rich 4 fin).1
  rw [Set.ncard_image_of_injective _ affineLine_inj,Set.ncard_coe_finset] at cmp
  exact ⟨A,B,bound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast cmp) (by norm_num))⟩

/-- An explicit lower bound on the extremal quantity used by the upstream
Erdős 101 statement, realized by quartic graphs on the integer grid. -/
theorem erdos101_max_loglog (n : ℕ) (hn : 128≤n) :
    (n:ℝ)*(Real.log (Real.log (n:ℝ))-Real.log 4) ≤
      24576*(Erdos101.numLinesWithFourPointMax n:ℝ) := by
  classical
  obtain ⟨A,B,bound⟩ := quarticGrid_lower n hn
  let S := quarticGrid A B 0 0 (range n)
  have fin : S.Finite := (range n).finite_toSet.image _
  have card : S.ncard=n := by
    rw [show S=graphPoint A B 0 0 '' (range n : Set ℕ) from rfl,
      Set.ncard_image_of_injective _ (injGraph _ _ _ _)]
    simp
  have sup : (linesWithPointsFor 4 S).ncard ≤ Erdos101.numLinesWithFourPointMax n := by
    apply le_csSup
    · refine ⟨n^2,?_⟩
      rintro _ ⟨T,hT,hfin,_,rfl⟩
      exact hT ▸ (finite_rich 4 hfin).2
    · exact ⟨S,card,fin,quarticGrid_no_five _ _ _ _ _,rfl⟩
  exact bound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast sup) (by norm_num))

end Erdos101Quartic

#print axioms Erdos101Quartic.quarticGrid_no_five
#print axioms Erdos101Quartic.quarticGrid_upper
#print axioms Erdos101Quartic.quarticGrid_power_upper
#print axioms Erdos101Quartic.quarticGrid_lower
#check Erdos101Quartic.erdos101_max_loglog
#print axioms Erdos101Quartic.erdos101_max_loglog
