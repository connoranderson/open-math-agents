import Seven

/-!
The sharp occupancy bound when a residue class is absent. Endpoints are
arbitrary, so the seven fibers may have two different lengths.
-/

namespace Erdos142Seven
open Finset

private lemma upper_for_set {N : ℕ} (s : Finset ℕ) (hs : s⊆Icc 1 N)
    (hf : (s:Set ℕ).IsAPOfLengthFree 7) : s.card ≤ r 7 N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨s,hs,hf,rfl⟩
  refine ⟨(Icc 1 N : Finset ℕ).card, ?_⟩
  rintro _ ⟨t,ht,_,rfl⟩
  exact card_le_card ht

private lemma extremizer (N : ℕ) : ∃ s : Finset ℕ, s ⊆ Icc 1 N ∧
    (s:Set ℕ).IsAPOfLengthFree 7 ∧ s.card=r 7 N := by
  let sizes := { Finset.card s | (s : Finset ℕ) (_ : s⊆Icc 1 N) (_ : (s:Set ℕ).IsAPOfLengthFree (7:ℕ)) }
  have hn : sizes.Nonempty := by
    refine ⟨0,∅,empty_subset _,?_,rfl⟩
    apply (free_iff (k:=7) (by decide) _).mpr
    intro a d hd ha
    simpa using ha 0 (by decide)
  have hb : BddAbove sizes := by
    refine ⟨(Icc 1 N : Finset ℕ).card,?_⟩
    rintro _ ⟨s,hs,_,rfl⟩
    exact card_le_card hs
  obtain ⟨s,hs,hf,he⟩ := Nat.sSup_mem hn hb
  exact ⟨s,hs,hf,he⟩

private lemma fiber_bound {q t : ℕ} (ht : t<7) (s : Finset ℕ)
    (hs : s⊆Icc 1 (7*q+t)) (hf : (s:Set ℕ).IsAPOfLengthFree 7) (j : Fin 7) :
    (s.filter (fun x => (x-1)%7=j.val)).card ≤ r 7 (q + if j.val<t then 1 else 0) := by
  let B := s.filter (fun x => (x-1)%7=j.val)
  let C := B.image (fun x => (x-1)/7+1)
  have hcard : C.card=B.card := card_image_of_injOn fun x hx y hy he => by
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    have ax := (mem_Icc.mp (hs (mem_filter.mp hx).1)).1
    have ay := (mem_Icc.mp (hs (mem_filter.mp hy).1)).1
    change (x-1)%7=j.val at h₁
    change (y-1)%7=j.val at h₂
    change (x-1)/7+1=(y-1)/7+1 at he
    omega
  have hI : C ⊆ Icc 1 (q + if j.val<t then 1 else 0) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h := mem_Icc.mp (hs (mem_filter.mp hx).1)
    have hx' := (mem_filter.mp hx).2
    change (x-1)%7=j.val at hx'
    split <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hfree : (C:Set ℕ).IsAPOfLengthFree 7 := by
    apply (free_iff (k:=7) (by decide) _).mpr
    intro a d hd ha
    obtain ⟨x,_,he⟩ := mem_image.mp (ha 0 (by decide))
    change (x-1)/7+1=a+0*d at he
    have ha1 : 1≤a := by omega
    apply (free_iff (k:=7) (by decide) _).mp hf (7*(a-1)+j.val+1) (7*d) (by omega)
    intro i hi
    obtain ⟨y,hy,he'⟩ := mem_image.mp (ha i hi)
    have hy' := (mem_filter.mp hy).1
    have hpos := (mem_Icc.mp (hs hy')).1
    have hr := (mem_filter.mp hy).2
    change (y-1)%7=j.val at hr
    change (y-1)/7+1=a+i*d at he'
    have hid : y=7*(a-1)+j.val+1+i*(7*d) := by
      rw [show i*(7*d)=7*(i*d) by ring]
      omega
    exact hid ▸ hy'
  simpa only [hcard] using upper_for_set C hI hfree

private lemma sum_seven (t A B : ℕ) (ht : t<7) :
    (∑ j : Fin 7, if j.val<t then A else B) = t*A+(7-t)*B := by
  interval_cases t <;> norm_num [Fin.sum_univ_succ] <;> omega

/-- The most favorable missing residue is one of the shorter fibers. -/
theorem missing_residue_upper {q t : ℕ} (ht : t<7) (s : Finset ℕ)
    (hs : s⊆Icc 1 (7*q+t)) (hf : (s:Set ℕ).IsAPOfLengthFree 7)
    (c : Fin 7) (hc : ∀ x∈s, (x-1)%7≠c.val) :
    s.card ≤ t*r 7 (q+1)+(6-t)*r 7 q := by
  let residue (x : ℕ) : Fin 7 := ⟨(x-1)%7,Nat.mod_lt _ (by decide)⟩
  have hsum : s.card = ∑ j ∈ univ.erase c, (s.filter (fun x => residue x=j)).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_erase.mpr ⟨fun h => hc x hx (congrArg Fin.val h),mem_univ _⟩
  rw [hsum]
  let g (j : Fin 7) := if j.val<t then r 7 (q+1) else r 7 q
  have bound (j : Fin 7) : (s.filter (fun x => residue x=j)).card ≤ g j := by
    have h := fiber_bound ht s hs hf j
    by_cases hj : j.val<t <;> simpa only [g, hj, if_true, if_false, Nat.add_zero, residue, Fin.ext_iff] using h
  refine (sum_le_sum (fun j _ => bound j)).trans ?_
  have hmono : r 7 q ≤ r 7 (q+1) := by
    obtain ⟨u,hu,hf,he⟩ := extremizer q
    exact he ▸ upper_for_set u (hu.trans (Icc_subset_Icc_right (by omega))) hf
  have hsum' := sum_erase_add univ g (mem_univ c)
  have he := sum_seven t (r 7 (q+1)) (r 7 q) ht
  change (∑ j, g j) = _ at he
  have hl : r 7 q ≤ g c := by dsimp [g]; split <;> omega
  have hm : 7-t=(6-t)+1 := by omega
  rw [hm, Nat.add_mul, one_mul] at he
  omega


/-- Independent extremizers in the six surviving fibers attain the upper bound. -/
theorem missing_residue_attain (q t : ℕ) (ht : t<7) :
    ∃ s : Finset ℕ, s⊆Icc 1 (7*q+t) ∧ (s:Set ℕ).IsAPOfLengthFree 7 ∧
      (∀ x∈s, x%7≠0) ∧ s.card=t*r 7 (q+1)+(6-t)*r 7 q := by
  classical
  choose A hA hfA hcA using fun j : Fin 6 => extremizer (q + if j.val<t then 1 else 0)
  let R (j : Fin 6) := (A j).image (fun x => 7*(x-1)+j.val+1)
  let S := univ.biUnion R
  have point {j : Fin 6} {y : ℕ} (hy : y∈R j) :
      ∃ x∈A j, 0<x ∧ y=7*(x-1)+j.val+1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,(mem_Icc.mp (hA j hx)).1,rfl⟩
  have row {y : ℕ} (hy : y∈S) : ∃ j : Fin 6, y∈R j := by
    obtain ⟨j,_,hy⟩ := mem_biUnion.mp hy
    exact ⟨j,hy⟩
  have hmod {y : ℕ} (hy : y∈S) : y%7≠0 := by
    obtain ⟨j,hj⟩ := row hy
    obtain ⟨x,hx,hp,rfl⟩ := point hj
    have := j.isLt
    omega
  refine ⟨S,?_,?_,fun _ h => hmod h,?_⟩
  · intro y hy
    obtain ⟨j,hj⟩ := row hy
    obtain ⟨x,hx,hp,rfl⟩ := point hj
    have hb := (mem_Icc.mp (hA j hx)).2
    have := j.isLt
    split at hb <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  · apply (punctured_iff _ (fun _ h => hmod h)).mpr
    intro j
    apply (free_iff (k:=7) (by decide) _).mpr
    intro a d hd ha
    have extract (i : ℕ) (hi : i<7) :
        ∃ l : Fin 6, j.val=l.val+1 ∧ a+i*d+1∈A l := by
      obtain ⟨l,hl⟩ := row (show 7*(a+i*d)+j.val∈S from ha i hi)
      obtain ⟨x,hx,hp,he⟩ := point hl
      have h₁ := l.isLt
      have h₂ := j.isLt
      refine ⟨l,by omega,?_⟩
      rwa [show a+i*d+1=x by omega]
    obtain ⟨l,hl,_⟩ := extract 0 (by decide)
    apply (free_iff (k:=7) (by decide) _).mp (hfA l) (a+1) d hd
    intro i hi
    obtain ⟨l',hl',hh⟩ := extract i hi
    have heq : l'=l := Fin.ext (by omega)
    change a+1+i*d∈A l
    simpa only [heq,show a+1+i*d=a+i*d+1 by omega] using hh
  · have hdis : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint R := by
      intro i _ j _ hne
      apply disjoint_left.mpr
      intro y hi hj
      obtain ⟨x,hx,hp,he⟩ := point hi
      obtain ⟨x',hx',hp',he'⟩ := point hj
      have := i.isLt
      have := j.isLt
      exact hne (Fin.ext (by omega))
    have hR (j : Fin 6) : (R j).card = if j.val<t then r 7 (q+1) else r 7 q := by
      have hj : (R j).card=(A j).card := card_image_of_injOn fun x hx y hy he => by
        have hx' := (mem_Icc.mp (hA j hx)).1
        have hy' := (mem_Icc.mp (hA j hy)).1
        change 7*(x-1)+j.val+1=7*(y-1)+j.val+1 at he
        omega
      rw [hj,hcA]
      split <;> simp_all
    rw [show S=univ.biUnion R by rfl, card_biUnion hdis]
    simp_rw [hR]
    generalize r 7 (q+1) = u
    generalize r 7 q = v
    interval_cases t <;> norm_num [Fin.sum_univ_succ] <;> omega

private lemma small_bounds : r 7 21≤18 ∧ r 7 22≤19 := by
  have h7 : r 7 7 ≤ 6 := by
    obtain ⟨s,hs,hf,he⟩ := extremizer 7
    rw [← he]
    let I : Finset ℕ := Icc 1 7
    have hlt : s ≠ I := by
      rintro he
      apply (free_iff (k:=7) (by decide) _).mp hf 1 1 (by decide)
      intro i hi
      rw [he]
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hcard := card_lt_card (ssubset_of_subset_of_ne (show s⊆I from hs) hlt)
    have : I.card=7 := by decide
    omega
  have h1 : r 7 1 ≤ 1 := by
    obtain ⟨s,hs,hf,he⟩ := extremizer 1
    simpa [← he] using card_le_card hs
  have h14 := subadditive 7 7 7 (by decide)
  have h21 := subadditive 7 14 7 (by decide)
  have h22 := subadditive 7 21 1 (by decide)
  change r 7 14 ≤ r 7 7+r 7 7 at h14
  change r 7 21 ≤ r 7 14+r 7 7 at h21
  change r 7 22 ≤ r 7 21+r 7 1 at h22
  omega

/-- The 111-point witness at 149, and any potential 112-point witness at
150, must use all seven residues. This deduction has no table hypotheses. -/
theorem full_residues {N : ℕ} (hN : N=149 ∨ N=150) (s : Finset ℕ)
    (hs : s⊆Icc 1 N) (hf : (s:Set ℕ).IsAPOfLengthFree 7)
    (hcard : N-38 ≤ s.card) (c : Fin 7) : ∃ x∈s, (x-1)%7=c.val := by
  by_contra! h
  obtain ⟨h21,h22⟩ := small_bounds
  rcases hN with rfl | rfl
  · have hu := missing_residue_upper (q:=21) (t:=2) (by decide) s hs hf c h
    change s.card ≤ 2*r 7 22+4*r 7 21 at hu
    omega
  · have hu := missing_residue_upper (q:=21) (t:=3) (by decide) s hs hf c h
    change s.card ≤ 3*r 7 22+3*r 7 21 at hu
    omega

end Erdos142Seven
#print axioms Erdos142Seven.missing_residue_upper

#print axioms Erdos142Seven.missing_residue_attain

#print axioms Erdos142Seven.full_residues
