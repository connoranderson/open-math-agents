import QuartetSimilarities

/-! A quantitative rigidity statement for the minimum. A configuration with
two extra singleton representatives has the second-smallest possible count. -/
open Classical Finset MagnitudeCounting RectangularCircumradii EuclideanGeometry Erdos827
namespace HyperbolaQuartets

def gap (m r : ℕ) := ways r (m-1) 2

private theorem packed_gap (k r d : ℕ) (hr : r≤1) :
    4*(minimum (d+k+1) r+gap (d+k+1) r)+allowance (2*(k+1)+r) ≤
      4*ways (2*(k+1)+r) d 4 := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_add,mul_one]
    rw [Nat.add_comm 2 r,pair_singletons,attainment (d+1) r hr,gap,show d+1-1=d by omega,
      allowance,if_neg (by omega)]
    omega
  | succ k ih =>
    let s:=2*(k+1)+r
    have step:=allowance_step s
    have extra : s.choose 2 ≤ ways s d 2 := by rw [(expansions ..).2.2.1];omega
    have prev:=ih (d+1)
    rw [show 2*(k+1+1)+r=s+2 by dsimp [s];omega,pair_singletons,
      show d+(k+1)+1=d+1+k+1 by omega]
    change 4*(minimum (d+1+k+1) r+gap (d+1+k+1) r)+allowance s ≤ 4*ways s (d+1) 4 at prev
    omega

private theorem few_singles {T : Finset ℝ} (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (few : (singles square T).card<4) :
    excluded T=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro Q h
  obtain ⟨sub,size⟩:=mem_powersetCard.mp (excluded_singles nz gp h)
  have:=card_le_card sub
  omega

/-- Minimum, or at least the indicated positive gap above it. The branch is
determined by the number of different squared parameters. -/
theorem parameter_dichotomy (T : Finset ℝ) (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane))
    (m r : ℕ) (hr : r≤1) (size : T.card=2*m+r) :
    ((T.image square).card=m+r ∧ (rainbows (T.image point)).card=minimum m r) ∨
    (m+r<(T.image square).card ∧ minimum m r+gap m r≤(rainbows (T.image point)).card) := by
  let L:=(T.image square).card
  let s:=2*L-T.card
  let d:=T.card-L
  have lo : L≤T.card:=card_image_le
  have hi : T.card≤2*L:=card_le_mul_card_image _ _ (fun c _=>square_cap T c)
  have ss : (singles square T).card=s:=singles_card square T (square_cap T)
  have cc := circle_count T nz
  by_cases exactL : L=m+r
  · left
    refine ⟨exactL,?_⟩
    have sv : s=r:=by dsimp [s];omega
    have dv : d=m:=by dsimp [d];omega
    have f:=few_singles nz gp (by omega)
    rw [cc,f,sdiff_empty,sel_card square T (square_cap T)]
    change ways s d 4=_
    rw [sv,dv,attainment _ _ hr]
  · right
    have big : m+r<L := by omega
    refine ⟨big,?_⟩
    let k:=L-(m+r+1)
    have shift : d+k+1=m := by dsimp [d,k];omega
    have ss' : 2*(k+1)+r=s:=by dsimp [s,k];omega
    have sum := card_sdiff_add_card_eq_card (show excluded T⊆sel square T 4 from filter_subset ..)
    rw [sel_card square T (square_cap T),←cc] at sum
    change (rainbows (T.image point)).card+(excluded T).card=ways s d 4 at sum
    have pack:=packing_allowance (singles square T) (excluded T) (excluded_singles nz gp) (excluded_packing nz gp)
    rw [ss] at pack
    have lower:=packed_gap k r d hr
    rw [shift,ss'] at lower
    omega

theorem gap_positive {m r : ℕ} (hr : r≤1) (large : 5≤2*m+r) : 0<gap m r := by
  rw [gap,(expansions ..).2.2.1]
  by_cases two : m=2
  · have one : r=1:=by omega
    subst m;subst r;decide
  · have three : 3 ≤ m :=by omega
    have pos : 0<(m-1).choose 2:=Nat.choose_pos (by omega)
    omega

theorem optimizer_iff (T : Finset ℝ) (nz : ∀t∈T,t≠0)
    (gp : NoFourConcyclic (T.image point : Set Plane)) (m r : ℕ) (hr : r≤1)
    (size : T.card=2*m+r) (large : 5≤T.card) :
    (rainbows (T.image point)).card=minimum m r ↔ (T.image square).card=m+r := by
  have pos:=gap_positive hr (size ▸ large)
  rcases parameter_dichotomy T nz gp m r hr size with ⟨eq,ct⟩|⟨lt,low⟩ <;> omega

theorem gap_attained (d r : ℕ) (hr : r≤1) :
    let T:=extreme d (r+2)
    T.card=2*(d+1)+r ∧ (T.image square).card=d+1+r+1 ∧
      (rainbows (T.image point)).card=minimum (d+1) r+gap (d+1) r := by
  let T:=extreme d (r+2)
  have sz : T.card=2*d+(r+2):=extreme_size .. 
  have L : (T.image square).card=d+(r+2):=extreme_magnitudes ..
  change T.card=_ ∧ (T.image square).card=_ ∧ (rainbows (T.image point)).card=_
  refine ⟨by omega,by omega,?_⟩
  have ss:=singles_card square T (square_cap T)
  rw [sz,L] at ss
  have clean := few_singles (T:=T) (fun _=>extreme_nz) (extreme_general ..).2 (by omega)
  rw [circle_count _ (fun _=>extreme_nz),clean,sdiff_empty,sel_card square _ (square_cap _),sz,L,
    show 2*(d+(r+2))-(2*d+(r+2))=r+2 by omega,show 2*d+(r+2)-(d+(r+2))=d by omega,
    pair_singletons,attainment (d+1) r hr,gap,show d+1-1=d by omega]

theorem second_minimum (m r : ℕ) (hr : r≤1) (large : 5≤2*m+r) :
    IsLeast {k : ℕ | minimum m r<k ∧ ∃ T : Finset ℝ,T.card=2*m+r ∧ (∀t∈T,t≠0) ∧
        InGeneralPosition (T.image point : Set Plane) ∧ (rainbows (T.image point)).card=k}
      (minimum m r+gap m r) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have pos:=gap_positive hr large
  obtain ⟨sz,_,ct⟩:=gap_attained d r hr
  refine ⟨⟨by omega,extreme d (r+2),sz,fun _=>extreme_nz,extreme_general ..,ct⟩,?_⟩
  rintro k ⟨above,T,size,nz,gp,rfl⟩
  rcases parameter_dichotomy T nz gp.2 (d+1) r hr size with ⟨_,hit⟩|⟨_,higher⟩
  · exact (above.ne hit.symm).elim
  · exact higher

theorem seven_second :
    IsLeast {k : ℕ | 8<k ∧ ∃ T : Finset ℝ,T.card=7 ∧ (∀t∈T,t≠0) ∧
        InGeneralPosition (T.image point : Set Plane) ∧ (rainbows (T.image point)).card=k} 16 :=
  second_minimum 3 1 (by decide) (by decide)

#print axioms second_minimum
#print axioms seven_second
#print axioms optimizer_iff
#print axioms gap_attained
end HyperbolaQuartets
