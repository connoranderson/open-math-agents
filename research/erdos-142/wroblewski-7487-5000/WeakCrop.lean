import Window

namespace Erdos142Tail149
open Finset Erdos142Sphere Erdos142Nroot Erdos142Graded

/- The truncated-layer counting proof is adapted from the original Sphere module.
Its counting identity was previously private. -/
private lemma split_layer {q e t : ℕ} {qs : List ℕ} : t ∈ layer (q::qs) e ↔
    ∃ x<q, ∃ y∈layer qs (e-charge q x), charge q x ≤ e ∧ x*radix qs+y=t := by
  simp only [layer,mem_biUnion,mem_range]
  constructor
  · rintro ⟨x,hx,ht⟩
    split_ifs at ht with hc
    · obtain ⟨y,hy,he⟩ := mem_image.mp ht
      exact ⟨x,hx,y,hy,hc,he⟩
    · simp at ht
  · rintro ⟨x,hx,y,hy,hc,rfl⟩
    exact ⟨x,hx,by simp only [if_pos hc]; exact mem_image.mpr ⟨y,hy,rfl⟩⟩

private def block (q : ℕ) (qs : List ℕ) (e L x : ℕ) : Finset ℕ :=
  if charge q x ≤ e then (truncated qs (e-charge q x) (L-x*radix qs)).image (fun y => x*radix qs+y) else ∅

private lemma mem_block {q e L x t : ℕ} {qs : List ℕ} :
    t ∈ block q qs e L x ↔ ∃ y∈layer qs (e-charge q x),
      charge q x ≤ e ∧ x*radix qs+y=t ∧ t<L := by
  unfold block
  split_ifs with h
  · constructor
    · intro hmem
      obtain ⟨y,hy,hey⟩ := mem_image.mp hmem
      subst t
      obtain ⟨hm,hbound⟩ := mem_filter.mp (show y ∈ truncated qs (e-charge q x) (L-x*radix qs) from hy)
      exact ⟨y,hm,h,rfl,by omega⟩
    · rintro ⟨y,hm,_,rfl,hbound⟩
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hm,by omega⟩,rfl⟩
  · simp [h]

private lemma cons_card (q : ℕ) (qs : List ℕ) (e L : ℕ) :
    (truncated (q::qs) e L).card = ∑ x ∈ range q,
        if charge q x ≤ e then (truncated qs (e-charge q x) (L-x*radix qs)).card else 0 := by
  have parts : truncated (q::qs) e L = (range q).biUnion (block q qs e L) := by
    ext t
    simp only [truncated,mem_filter,split_layer,mem_biUnion,mem_range,mem_block]
    aesop
  have dis : ((range q : Finset ℕ) : Set ℕ).PairwiseDisjoint (block q qs e L) := by
    intro x hx z hz hne
    apply Finset.disjoint_left.mpr
    intro t htx htz
    obtain ⟨u,hu,_,eu,_⟩ := mem_block.mp htx
    obtain ⟨v,hv,_,ev,_⟩ := mem_block.mp htz
    have h₁ := twice_lt_radix hu
    have h₂ := twice_lt_radix hv
    exact hne (separate_digits (by omega) (by omega) (eu.trans ev.symm)).1
  rw [parts,card_biUnion dis]
  apply sum_congr rfl
  intro x hx
  by_cases h : charge q x ≤ e
  · simp only [block,if_pos h]
    apply card_image_of_injective
    intro y z he
    exact Nat.add_left_cancel he
  · simp [block,h]

private lemma truncated_full (qs : List ℕ) (e L : ℕ) (h : radix qs ≤ L) :
    truncated qs e L = layer qs e := by
  apply filter_eq_self.mpr
  intro y hy
  have := twice_lt_radix hy
  omega

private lemma clipped_spec (qs : List ℕ) (e L : ℕ) : clipped qs e L = (truncated qs e L).card := by
  induction qs generalizing e L with
  | nil => by_cases he : e=0 <;> by_cases hL : 0<L <;> simp [clipped,truncated,layer,he,hL,filter_singleton]
  | cons q qs ih =>
    by_cases hzero : L=0
    · simp [clipped,hzero,truncated]
    by_cases hfull : radix (q::qs) ≤ L
    · simp [clipped,hzero,hfull,truncated_full _ _ _ hfull,row_spec]
    · rw [clipped,if_neg hzero,if_neg hfull,cons_card]
      apply sum_congr rfl
      intro x hx
      by_cases h : charge q x ≤ e <;> simp [h,ih]


private lemma layer_free (qs : List ℕ) (q e : ℕ) (f : ℕ→ℕ)
    (he : qs.all (fun u => decide (Even u)) = true)
    (hJ : ∀ a<q, ∀ b<q, ∀ c<q, a+c=b+b → 2*f b≤f a+f c)
    (hlevel : ∀ a<q, ∀ b<q, ∀ c<q, a+c=b+b → f a=f b → f b=f c → a=c)
    (A : Finset ℕ) (hA : ∀ z∈A, ∃ x<q, f x≤e ∧ ∃ u∈layer qs (e-f x), x*radix qs+u=z) :
    ThreeAPFree (A:Set ℕ) := by
  apply threeAPFree_iff_eq_right.mpr
  intro a ha b hb c hc h
  obtain ⟨x,hx,hxf,u,hu,rfl⟩ := hA a ha
  obtain ⟨y,hy,hyf,v,hv,rfl⟩ := hA b hb
  obtain ⟨z,hz,hzf,t,ht,rfl⟩ := hA c hc
  have h₁ : 2*u<radix qs := twice_lt_radix hu
  have h₂ : 2*v<radix qs := twice_lt_radix hv
  have h₃ : 2*t<radix qs := twice_lt_radix ht
  have sep := separate_digits (x:=x+z) (y:=y+y) (a:=u+t) (b:=v+v) (r:=radix qs)
     (by omega) (by omega) (by simpa only [add_mul] using
     (show (x*(radix qs)+z*(radix qs))+(u+t)=(y*(radix qs)+y*(radix qs))+(v+v) by omega))
  have allEven : ∀ a∈qs, Even a := by simpa using he
  have top := hJ x hx y hy z hz sep.1
  have bot := midpoint_layers qs allEven hu hv ht sep.2
  have ut := bot.2 (by omega)
  have uv : u=v := by omega
  subst t
  subst v
  have unique {i j u : ℕ} (hu : u∈layer qs i) (hu' : u∈layer qs j) : i=j := by
    have hi := (midpoint_layers qs allEven hu hu hu' rfl).1
    have hj := (midpoint_layers qs allEven hu' hu' hu rfl).1
    omega
  have xy := unique hu hv
  have yz := unique hv ht
  rw [hlevel x hx y hy z hz sep.1 (by omega) (by omega)]

theorem weak_crop (qs : List ℕ) (q e c lo hi k : ℕ)
    (he : qs.all (fun u => decide (Even u)) = true)
    (hshape : ∀ a b t : Fin q, a.val+t.val=b.val+b.val →
      2*slope c b≤slope c a+slope c t ∧ (slope c a=slope c b → slope c b=slope c t → a=t))
    (hl : lo≤hi)
    (hk : (∑ x∈range q, if slope c x≤e then
      clipped qs (e-slope c x) (hi-x*radix qs) - clipped qs (e-slope c x) (lo-x*radix qs) else 0)=k) :
    Pack k (hi-lo-1) := by
  classical
  let f := slope c
  let M := radix qs
  let lower (x h : ℕ) := truncated qs (e-f x) (h-x*M)
  let piece (x : ℕ) := if f x≤e then
      ((lower x hi) \ (lower x lo)).image (fun y => x*M+y) else ∅
  let A := (range q).biUnion piece
  have memPiece {x z : ℕ} : z∈piece x ↔ f x≤e ∧ ∃ u∈layer qs (e-f x), x*M+u=z ∧ lo≤z ∧ z<hi := by
    by_cases h : f x≤e
    · simp only [piece,if_pos h,mem_image,mem_sdiff,lower,truncated,mem_filter]
      constructor
      · rintro ⟨u,⟨⟨hu,hu1⟩,hu2⟩,rfl⟩
        exact ⟨h,u,hu,rfl,by by_contra! bad; exact hu2 ⟨hu,by omega⟩,by omega⟩
      · rintro ⟨_,u,hu,rfl,h0,h1⟩
        exact ⟨u,⟨⟨hu,by omega⟩,fun hh => by have := hh.2; omega⟩,rfl⟩
    · simp [piece,h]
  have memA {z : ℕ} : z∈A ↔ ∃ x<q, f x≤e ∧ ∃ u∈layer qs (e-f x), x*M+u=z ∧ lo≤z ∧ z<hi := by
    simp only [A,mem_biUnion,mem_range,memPiece]
  have bounds {z : ℕ} (hz : z∈A) : lo≤z ∧ z<hi := by
    obtain ⟨_,_,_,_,_,_,h,h'⟩ := memA.mp hz
    exact ⟨h,h'⟩
  have dis : ((range q : Finset ℕ) : Set ℕ).PairwiseDisjoint piece := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,u,hu,eu,_,_⟩ := memPiece.mp hz
    obtain ⟨_,v,hv,ev,_,_⟩ := memPiece.mp hz'
    have h₁ : 2*u<M := twice_lt_radix hu
    have h₂ : 2*v<M := twice_lt_radix hv
    exact hxy (separate_digits (by omega) (by omega) (eu.trans ev.symm)).1
  have card : A.card=k := by
    change ((range q).biUnion piece).card=k
    rw [card_biUnion dis,←hk]
    apply sum_congr rfl
    intro x hx
    by_cases h : f x≤e
    · have sub : lower x lo ⊆ lower x hi := by
        intro y hy
        obtain ⟨h1,h2⟩ := mem_filter.mp (show y∈truncated qs (e-f x) (lo-x*M) from hy)
        exact mem_filter.mpr ⟨h1,by omega⟩
      simp only [piece,if_pos h]
      rw [card_image_of_injective _ (fun u v huv => Nat.add_left_cancel huv),card_sdiff_of_subset sub]
      simp only [f] at h ⊢
      simp [h,lower,f,M,clipped_spec]
    · change (piece x).card = if f x≤e then _ else _
      simp [piece,h]
  have hfree : ThreeAPFree (A:Set ℕ) := by
    apply layer_free qs q e f he
    · intro a ha b hb t ht eq
      exact (hshape ⟨a,ha⟩ ⟨b,hb⟩ ⟨t,ht⟩ eq).1
    · intro a ha b hb t ht eq hab hbt
      exact congrArg Fin.val ((hshape ⟨a,ha⟩ ⟨b,hb⟩ ⟨t,ht⟩ eq).2 hab hbt)
    · intro z hz
      obtain ⟨x,hx,h,u,hu,eu,_,_⟩ := memA.mp hz
      exact ⟨x,hx,h,u,hu,eu⟩
  have inj : Set.InjOn (fun z : ℕ => z-lo) A := by
    intro u hu v hv eq
    have h₁ := (bounds hu).1
    have h₂ := (bounds hv).1
    change u-lo=v-lo at eq
    omega
  refine ⟨A.image (fun z => z-lo),(card_image_of_injOn inj).trans card,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have h := bounds ha
    change a-lo≤hi-lo-1
    omega
  · intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    have h₁ := (bounds ha).1
    have h₂ := (bounds hb).1
    have h₃ := (bounds hd).1
    change (a-lo)+(d-lo)=(b-lo)+(b-lo) at eq
    exact congrArg (fun t => t-lo) (hfree ha hb hd (by omega))
end Erdos142Tail149
#print axioms Erdos142Tail149.weak_crop
