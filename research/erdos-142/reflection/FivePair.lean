import CenterGeometry

namespace Erdos142FivePair
open Finset Erdos142Centers

/-- Position in a five-term integer progression with signed starting point. -/
def hits (a d x : ℤ) : Prop :=
  x=a ∨ x=a+d ∨ x=a+2*d ∨ x=a+3*d ∨ x=a+4*d

def signedHit (a d x : ℤ) : Prop := hits a d x ∨ hits a d (-x)

/-- Relative positions of two reflected points in a five-term progression. -/
theorem positions {a d r : ℤ} (hd : 0<d) (hr : 0<r)
    (hl : hits a d (-r)) (hu : hits a d r) :
    hits a d 0 ∨ (signedHit a d (3*r) ∧ signedHit a d (5*r)) ∨
      (r=3*(d/2) ∧ signedHit a d (d/2) ∧ signedHit a d (5*(d/2))) := by
  unfold hits at hl hu
  rcases hl with hl|hl|hl|hl|hl <;> rcases hu with hu|hu|hu|hu|hu <;>
    simp only [signedHit,hits] <;> omega

private theorem hits_iff {a d x : ℤ} : hits a d x ↔ ∃ j : Fin 5, x=a+(j.val:ℤ)*d := by
  constructor
  · intro h
    rcases h with h|h|h|h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨2,by simpa using h⟩
    · exact ⟨3,by simpa using h⟩
    · exact ⟨4,by simpa using h⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp [hits]

/-- Reversing an arithmetic progression preserves a positive common difference. -/
theorem free_of_reflection {k : ℕ} {A B : Finset ℤ}
    (href : ∀ x∈A, -x∈B) (hf : free k B) : free k A := by
  intro a d hd
  obtain ⟨j,hj⟩ := hf (-(a+((k-1 : ℕ):ℤ)*d)) d hd
  have hle : j.val≤k-1 := by have := j.isLt; omega
  let i : Fin k := ⟨k-1-j.val, by have := j.isLt; omega⟩
  refine ⟨i,?_⟩
  intro hi
  apply hj
  have hx := href _ hi
  have he : -(a+(i.val:ℤ)*d) = -(a+((k-1 : ℕ):ℤ)*d)+(j.val:ℤ)*d := by
    dsimp [i]
    rw [Nat.cast_sub hle]
    ring
  exact he ▸ hx

theorem mirror_single {C : Finset ℤ} {r : ℤ} (hs : ∀ x : ℤ, x∈C ↔ -x∈C)
    (hf : free 5 (insert r C)) : free 5 (insert (-r) C) := by
  apply free_of_reflection (B := insert r C) _ hf
  intro x hx
  rcases mem_insert.mp hx with h|h
  · apply mem_insert.mpr
    exact Or.inl (by omega)
  · exact mem_insert_of_mem ((hs x).mp h)

/-- On a zero-free symmetric core, individually admissible mirror points
conflict precisely in the two displayed configurations. Doubled coordinates
permit both integer and half-integer centers of the original interval. -/
theorem obstruction (C : Finset ℤ) (r : ℤ) (hr : 0<r) (h0 : 0∉C)
    (hs : ∀ x : ℤ, x∈C ↔ -x∈C)
    (hplus : free 5 (insert r C)) (hminus : free 5 (insert (-r) C)) :
    ¬free 5 (insert r (insert (-r) C)) ↔
    ((3*r∈C ∧ 5*r∈C) ∨ ∃ u : ℤ, r=3*u ∧ u∈C ∧ 5*u∈C) := by
  constructor
  · intro bad
    change ¬∀ a d : ℤ, 0<d → ∃ j : Fin 5, a+(j.val:ℤ)*d ∉ _ at bad
    push Not at bad
    obtain ⟨a,d,hd,all⟩ := bad
    have mem {x : ℤ} (hx : hits a d x) : x∈insert r (insert (-r) C) := by
      obtain ⟨j,rfl⟩ := hits_iff.mp hx
      exact all j
    obtain ⟨i,hi⟩ := hplus a d hd
    obtain ⟨j,hj⟩ := hminus a d hd
    have negpin : hits a d (-r) := by
      apply hits_iff.mpr
      refine ⟨i,?_⟩
      have hh := all i
      simp only [mem_insert] at hi hh
      tauto
    have pospin : hits a d r := by
      apply hits_iff.mpr
      refine ⟨j,?_⟩
      have hh := all j
      simp only [mem_insert] at hj hh
      tauto
    have carry {z : ℤ} (hpos : 0<z) (hne : z≠r) (hh : signedHit a d z) : z∈C := by
      rcases hh with hh|hh
      · have h:=mem hh
        simp only [mem_insert] at h
        rcases h with h|h|h
        · contradiction
        · omega
        · exact h
      · have h:=mem hh
        apply (hs z).mpr
        simp only [mem_insert] at h
        rcases h with h|h|h <;> omega
    rcases positions hd hr negpin pospin with hz|⟨h3,h5⟩|⟨he,h1,h5⟩
    · have h:=mem hz
      simp only [mem_insert] at h
      rcases h with h|h|h <;> first | omega | exact (h0 h).elim
    · exact Or.inl ⟨carry (by omega) (by omega) h3,carry (by omega) (by omega) h5⟩
    · exact Or.inr ⟨d/2,he,carry (by omega) (by omega) h1,carry (by omega) (by omega) h5⟩
  · have obstruct (u : ℤ) (hu : 0<u) (hneg : -3*u∈insert r (insert (-r) C))
        (hneg' : -u∈insert r (insert (-r) C))
        (hpos : u∈insert r (insert (-r) C)) (hpos' : 3*u∈insert r (insert (-r) C))
        (hlast : 5*u∈insert r (insert (-r) C)) : ¬free 5 (insert r (insert (-r) C)) := by
      intro hf
      obtain ⟨j,hj⟩ := hf (-3*u) (2*u) (by omega)
      apply hj
      fin_cases j
      · change -3*u+0*(2*u)∈_
        rw [show -3*u+0*(2*u) = -3*u by ring]
        exact hneg
      · change -3*u+1*(2*u)∈_
        rw [show -3*u+1*(2*u) = -u by ring]
        exact hneg'
      · change -3*u+2*(2*u)∈_
        rw [show -3*u+2*(2*u) = u by ring]
        exact hpos
      · change -3*u+3*(2*u)∈_
        rw [show -3*u+3*(2*u) = 3*u by ring]
        exact hpos'
      · change -3*u+4*(2*u)∈_
        rw [show -3*u+4*(2*u) = 5*u by ring]
        exact hlast
    have inside {x : ℤ} (hx : x∈C) : x∈insert r (insert (-r) C) :=
      mem_insert_of_mem (mem_insert_of_mem hx)
    have pr : r∈insert r (insert (-r) C) := mem_insert_self _ _
    have nr : -r∈insert r (insert (-r) C) := mem_insert_of_mem (mem_insert_self _ _)
    rintro (⟨h3,h5⟩|⟨u,he,h1,h5⟩)
    · refine obstruct r hr ?_ nr pr (inside h3) (inside h5)
      rw [show -3*r= -(3*r) by ring]
      exact inside ((hs _).mp h3)
    · refine obstruct u (by omega) ?_ (inside ((hs _).mp h1)) (inside h1) ?_ (inside h5)
      · rwa [show -3*u= -r by omega]
      · rwa [← he]

/-- Assign each singly admissible radius to an occupied multiple of five.
Two distinct missing radii cannot use the same obstruction, because one
of the two candidate radii must already be occupied. -/
theorem radius_count (C E : Finset ℤ) (h0 : 0∉C) (hs : ∀ x : ℤ, x∈C ↔ -x∈C)
    (he : ∀ r∈E, 0<r ∧ r∉C ∧ free 5 (insert r C) ∧
      ¬free 5 (insert r (insert (-r) C))) :
    E.card ≤ (C.filter fun b => 0<b ∧ 5∣b).card ∧
      ∀ r∈E, ∃ b∈C, 5∣b ∧ 5*r≤3*b := by
  classical
  let u := fun r : ℤ => if 3*r∈C ∧ 5*r∈C then r else r/3
  have spec (r : ℤ) (hr : r∈E) : 0<u r ∧ 5*u r∈C ∧
      ((r=u r ∧ 3*u r∈C) ∨ (r=3*u r ∧ u r∈C)) := by
    obtain ⟨pos,_,hp,hbad⟩ := he r hr
    have h := (obstruction C r pos h0 hs hp (mirror_single hs hp)).mp hbad
    by_cases big : 3*r∈C ∧ 5*r∈C
    · simpa only [u,if_pos big] using
        (show 0<r ∧ 5*r∈C ∧ ((r=r ∧ 3*r∈C) ∨ (r=3*r ∧ r∈C)) from
          ⟨pos,big.2,Or.inl ⟨rfl,big.1⟩⟩)
    · obtain ⟨v,hv,hmem,h5⟩ := h.resolve_left big
      have q : r/3=v := by omega
      simp only [u,if_neg big,q]
      exact ⟨by omega,h5,Or.inr ⟨hv,hmem⟩⟩
  constructor
  · apply card_le_card_of_injOn (fun r => 5*u r)
    · intro r hr
      obtain ⟨hu,hmem,_⟩ := spec r hr
      change 5*u r ∈ C.filter _
      exact mem_filter.mpr ⟨hmem,by omega,⟨u r,rfl⟩⟩
    · intro r hr s hs' eq
      change 5*u r=5*u s at eq
      have same : u r=u s := by omega
      obtain ⟨_,_,rr⟩ := spec r hr
      obtain ⟨_,_,ss⟩ := spec s hs'
      rw [← same] at ss
      rcases rr with ⟨r1,r2⟩|⟨r1,r2⟩ <;> rcases ss with ⟨s1,s2⟩|⟨s1,s2⟩
      · omega
      · exact ((he r hr).2.1 (r1 ▸ s2)).elim
      · exact ((he s hs').2.1 (s1 ▸ r2)).elim
      · omega
  · intro r hr
    obtain ⟨hu,hmem,hh⟩ := spec r hr
    refine ⟨5*u r,hmem,⟨u r,rfl⟩,?_⟩
    rcases hh with ⟨h,_⟩|⟨h,_⟩ <;> omega

/-- The obstruction can attain radius three fifths of the core radius. -/
theorem sharp : ∃ C : Finset ℤ, (∀ x∈C, |x|≤5) ∧ 0∉C ∧
    (∀ x : ℤ, x∈C ↔ -x∈C) ∧ free 5 (insert 3 C) ∧
    ¬free 5 (insert 3 (insert (-3) C)) := by
  let C : Finset ℤ := {-5,-1,1,5}
  have symm : ∀ x : ℤ, x∈C ↔ -x∈C := by
    intro x
    simp [C]
    omega
  have single : free 5 (insert 3 C) := by
    intro a d hd
    by_contra! hall
    have h0 := hall (0 : Fin 5)
    have h1 := hall (1 : Fin 5)
    have h2 := hall (2 : Fin 5)
    have h3 := hall (3 : Fin 5)
    have h4 := hall (4 : Fin 5)
    norm_num [C] at h0 h1 h2 h3 h4
    omega
  have zero : (0:ℤ)∉C := by decide
  refine ⟨C,?_,zero,symm,single,?_⟩
  · intro x hx
    simp only [C,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide
  · apply (obstruction C 3 (by decide) zero symm single (mirror_single symm single)).mpr
    exact Or.inr ⟨1,by decide,by decide,by decide⟩

end Erdos142FivePair

#print axioms Erdos142FivePair.obstruction
#print axioms Erdos142FivePair.radius_count
#print axioms Erdos142FivePair.sharp
