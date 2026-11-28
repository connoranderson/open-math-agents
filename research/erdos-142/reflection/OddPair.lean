import FivePair

namespace Erdos142OddPair
open Finset Erdos142Centers

/-- Any odd-length progression containing opposite nonzero integers but
omitting zero contains, up to signs, every odd multiple 1,3,…,2h+1 of
one and the same positive integer. The opposite pins are an interior level. -/
theorem odd_levels {h : ℕ} {a d r : ℤ} (hd : 0<d) (hr : 0<r)
    (C : Finset ℤ) (hall : ∀ j : Fin (2*h+1), a+(j.val:ℤ)*d ∈ C) (hz : 0∉C)
    (hn : ∃ i : Fin (2*h+1), a+(i.val:ℤ)*d= -r)
    (hp : ∃ j : Fin (2*h+1), a+(j.val:ℤ)*d=r) :
    ∃ w<h, ∃ t : ℤ, 0<t ∧ r=(2*(w:ℤ)+1)*t ∧
      ∀ u : ℕ, u≤h → (2*(u:ℤ)+1)*t∈C ∨ -((2*(u:ℤ)+1)*t)∈C := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hp
  have ile := i.isLt
  have jle := j.isLt
  have hij : i.val<j.val := by
    by_contra! hn
    have hz' : (j.val:ℤ)≤(i.val:ℤ) := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hz' hd.le
    linarith
  let w : ℕ := (j.val-i.val)/2
  have gap : j.val=i.val+2*w+1 := by
    by_contra h
    have even : j.val=i.val+2*w := by dsimp [w] at h ⊢; omega
    have even' : (j.val:ℤ)=(i.val:ℤ)+2*(w:ℤ) := by exact_mod_cast even
    obtain hh := hall ⟨i.val+w,by omega⟩
    change a+((i.val+w:ℕ):ℤ)*d∈C at hh
    have he : a+((i.val+w:ℕ):ℤ)*d=0 := by
      push_cast
      rw [even'] at hj
      nlinarith only [hi,hj]
    exact hz (he ▸ hh)
  have gap' : (j.val:ℤ)=(i.val:ℤ)+2*(w:ℤ)+1 := by exact_mod_cast gap
  have delta : 2*r=(2*(w:ℤ)+1)*d := by
    rw [gap'] at hj
    nlinarith only [hi,hj]
  let t := r-(w:ℤ)*d
  have step : d=2*t := by
    dsimp [t]
    nlinarith only [delta]
  have pin : r=(2*(w:ℤ)+1)*t := by
    rw [step] at delta
    nlinarith only [delta]
  let b := i.val+w
  have form (v : ℕ) : a+(v:ℤ)*d=(2*((v:ℤ)-(b:ℤ))-1)*t := by
    dsimp [b]
    rw [step,pin] at hi
    rw [step]
    nlinarith only [hi]
  have blim : b≤2*h := by dsimp [b]; omega
  refine ⟨w,by omega,t,by omega,pin,?_⟩
  intro u hu
  by_cases hb : h≤b
  · right
    have hub : u≤b := by omega
    have he := hall ⟨b-u,by omega⟩
    change a+((b-u:ℕ):ℤ)*d∈C at he
    rw [form (b-u),Nat.cast_sub hub] at he
    convert he using 1
    ring
  · left
    have he := hall ⟨b+u+1,by omega⟩
    change a+((b+u+1:ℕ):ℤ)*d∈C at he
    rw [form (b+u+1)] at he
    push_cast at he
    convert he using 1
    ring

/-- An odd progression created only by adding a reflected pair fills out,
under reflection, the odd levels of an entire centered progression. -/
theorem odd_obstruction (h : ℕ) (C : Finset ℤ) (r : ℤ) (hr : 0<r) (h0 : 0∉C)
    (symm : ∀ x : ℤ, x∈C ↔ -x∈C)
    (hplus : free (2*h+1) (insert r C)) (hminus : free (2*h+1) (insert (-r) C)) :
    ¬free (2*h+1) (insert r (insert (-r) C)) ↔
      ∃ w<h, ∃ t : ℤ, 0<t ∧ r=(2*(w:ℤ)+1)*t ∧
        ∀ u : ℕ, u≤h → u≠w → (2*(u:ℤ)+1)*t∈C := by
  let S := insert r (insert (-r) C)
  have zero : 0∉S := by
    intro hzero
    rcases mem_insert.mp hzero with he | hrest
    · omega
    · rcases mem_insert.mp hrest with he | hc
      · omega
      · exact h0 hc
  constructor
  · intro bad
    change ¬∀ a d : ℤ, 0<d → ∃ i : Fin (2*h+1), a+(i.val:ℤ)*d∉S at bad
    push Not at bad
    obtain ⟨a,d,hd,all⟩ := bad
    obtain ⟨i,hi⟩ := hplus a d hd
    obtain ⟨j,hj⟩ := hminus a d hd
    have negpin : a+(i.val:ℤ)*d= -r := by
      have hh := all i
      simp only [S,mem_insert] at hi hh
      tauto
    have pospin : a+(j.val:ℤ)*d=r := by
      have hh := all j
      simp only [S,mem_insert] at hj hh
      tauto
    obtain ⟨w,hw,t,ht,pin,levels⟩ :=
      odd_levels hd hr S all zero ⟨i,negpin⟩ ⟨j,pospin⟩
    refine ⟨w,hw,t,ht,pin,?_⟩
    intro u hu hne
    let x := (2*(u:ℤ)+1)*t
    have xp : 0<x := by dsimp [x]; positivity
    have xr : x≠r := by
      intro same
      have eq : (2*(u:ℤ)+1)*t = (2*(w:ℤ)+1)*t := same.trans pin
      have := mul_right_cancel₀ (ne_of_gt ht) eq
      exact hne (by omega)
    change x∈C
    have hx := levels u hu
    change x∈S ∨ -x∈S at hx
    simp only [S,mem_insert] at hx
    rcases hx with (e|e|yes)|(e|e|yes) <;> first | exact yes | exact (symm x).mpr yes | omega
  · rintro ⟨w,hw,t,ht,pin,levels⟩ hf
    have both (u : ℕ) (hu : u≤h) :
        (2*(u:ℤ)+1)*t∈S ∧ -((2*(u:ℤ)+1)*t)∈S := by
      by_cases eq : u=w
      · subst u
        rw [← pin]
        exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩
      · have hx := levels u hu eq
        exact ⟨mem_insert_of_mem (mem_insert_of_mem hx),
          mem_insert_of_mem (mem_insert_of_mem ((symm _).mp hx))⟩
    obtain ⟨i,hi⟩ := hf (-((2*(h:ℤ)+1)*t)) (2*t) (by omega)
    apply hi
    change -((2*(h:ℤ)+1)*t)+(i.val:ℤ)*(2*t)∈S
    by_cases low : i.val≤h
    · have he := (both (h-i.val) (by omega)).2
      rw [Nat.cast_sub low] at he
      convert he using 1
      ring
    · have ile := i.isLt
      have hle : h.succ ≤ (i.val : ℕ) := Nat.succ_le_of_lt (lt_of_not_ge low)
      have he := (both (i.val-(h+1)) (by omega)).1
      rw [Nat.cast_sub hle] at he
      push_cast at he
      convert he using 1
      ring

/-- Distinct obstructed radii are charged injectively to occupied positive
multiples of the odd progression length. -/
theorem odd_radius_count (h : ℕ) (C E : Finset ℤ) (h0 : 0∉C)
    (symm : ∀ x : ℤ, x∈C ↔ -x∈C)
    (he : ∀ r∈E, 0<r ∧ r∉C ∧ free (2*h+1) (insert r C) ∧
      ¬free (2*h+1) (insert r (insert (-r) C))) :
    E.card ≤ (C.filter fun b => 0<b ∧ (2*(h:ℤ)+1)∣b).card ∧
    ∀ r∈E, ∃ b∈C, (2*(h:ℤ)+1)∣b ∧ (2*(h:ℤ)+1)*r≤(2*(h:ℤ)-1)*b := by
  classical
  let k : ℤ := 2*(h:ℤ)+1
  have hk : 0<k := by dsimp [k]; positivity
  have choices (r : ℤ) : ∃ q : ℕ × ℤ, r∈E → q.1<h ∧ 0<q.2 ∧ r=(2*(q.1:ℤ)+1)*q.2 ∧
      ∀ u : ℕ, u≤h → u≠q.1 → (2*(u:ℤ)+1)*q.2∈C := by
    by_cases inside : r∈E
    · obtain ⟨hr,_,hp,bad⟩ := he r inside
      have hm : free (2*h+1) (insert (-r) C) := by
        apply Erdos142FivePair.free_of_reflection (B := insert r C) _ hp
        intro x hx
        rcases mem_insert.mp hx with e|hx
        · exact mem_insert.mpr (Or.inl (by omega))
        · exact mem_insert_of_mem ((symm _).mp hx)
      obtain ⟨w,hw,t,ht,pin,levels⟩ := (odd_obstruction h C r hr h0 symm hp hm).mp bad
      exact ⟨(w,t), fun _ => ⟨hw,ht,pin,levels⟩⟩
    · exact ⟨(0,0),fun hr => (inside hr).elim⟩
  choose q spec using choices
  have charge (r : ℤ) (hr : r∈E) : k*(q r).2∈C := by
    obtain ⟨hw,_,_,levels⟩ := spec r hr
    exact levels h le_rfl (by omega)
  constructor
  · apply card_le_card_of_injOn (fun r => k*(q r).2)
    · intro r hr
      change k*(q r).2 ∈ C.filter _
      exact mem_filter.mpr ⟨charge r hr,mul_pos hk (spec r hr).2.1,⟨(q r).2,rfl⟩⟩
    · intro r hr s hs eq
      change k*(q r).2=k*(q s).2 at eq
      have same : (q r).2=(q s).2 := mul_left_cancel₀ (ne_of_gt hk) eq
      obtain ⟨wr,_,pr,_⟩ := spec r hr
      obtain ⟨_,_,ps,other⟩ := spec s hs
      by_cases w : (q r).1=(q s).1
      · rw [pr,ps,w,same]
      · have present := other (q r).1 wr.le w
        rw [← same,← pr] at present
        exact ((he r hr).2.1 present).elim
  · intro r hr
    obtain ⟨hw,ht,pin,_⟩ := spec r hr
    refine ⟨k*(q r).2,charge r hr,⟨(q r).2,rfl⟩,?_⟩
    change k*r ≤ (2*(h:ℤ)-1)*(k*(q r).2)
    have upper : 2*((q r).1:ℤ)+1≤2*(h:ℤ)-1 := by omega
    calc
      k*r = k*((2*((q r).1:ℤ)+1)*(q r).2) := congrArg (k*·) pin
      _ ≤ k*((2*(h:ℤ)-1)*(q r).2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upper ht.le) hk.le
      _ = (2*(h:ℤ)-1)*(k*(q r).2) := by ring

end Erdos142OddPair

#print axioms Erdos142OddPair.odd_levels
#print axioms Erdos142OddPair.odd_obstruction
#print axioms Erdos142OddPair.odd_radius_count
