import Erdos827Bound.EvenConic
/-! Direct multiplicities for an odd number of points on the rectangular hyperbola. -/
open Finset
namespace MagnitudeGrowth
open MagnitudeCounting
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem solo {g : α → κ} {X : Finset α} (cap : FiberCap g X) {n : ℕ} (sz : X.card=2*n+1) :
    ∃v∈X, ∀u∈X,g u=g v → u=v := by
  classical
  by_contra! no
  have twice (r : κ) (hr : r∈X.image g) : (X.filter (fun u => g u=r)).card=2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    obtain ⟨u,hu,eq,ne⟩ := no v hv
    have sub : ({u,v}:Finset α) ⊆ X.filter (fun t => g t=g v) :=
      insert_subset (mem_filter.mpr ⟨hu,eq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,rfl⟩))
    have h := card_le_card sub
    rw [card_pair ne] at h
    exact le_antisymm (cap _) h
  have h := card_eq_sum_card_image g X
  rw [sum_const_nat twice,sz] at h
  omega

theorem all_odd_pairs {g : α → κ} {X : Finset α} (cap : FiberCap g X) {n P Q : ℕ}
    (sz : X.card=2*n+1) (hn : 5≤n)
    (G : Finset (Finset α)) (hg : ∀Y∈G,Y.card=5)
    (up12 : ∀T∈sel g X n,P ≤ (G.filter (· ⊆ T)).card)
    (up13 : ∀T∈sel g X (n+1),Q ≤ (G.filter (· ⊆ T)).card) :
    16*(P+Q) ≤ G.card := by
  classical
  obtain ⟨v,hv,unique⟩ := solo cap sz
  let Z := X.erase v
  have sizeZ : Z.card=2*n := by dsimp [Z];rw [card_erase_of_mem hv,sz];omega
  have capZ : FiberCap g Z := fun r => (card_le_card (filter_subset_filter _ (erase_subset ..))).trans (cap r)
  obtain ⟨f,capF,labels,coarse⟩ := pair_labels capZ sizeZ
  let W := sel f Z n
  have wc : W.card=2^n := full_pair_count capF sizeZ labels
  have core {S : Finset α} (hS : S∈W) : S ⊆ Z ∧ S.card=n ∧ Set.InjOn g (↑S:Set α) := by
    obtain ⟨zs,card,inj⟩ := mem_sel.mp hS
    exact ⟨zs,card,fun x hx y hy eq => inj hx hy (coarse x (zs hx) y (zs hy) eq)⟩
  let A := G.filter (fun Y => v∉Y)
  let B := G.filter (fun Y => v∈Y)
  have split : A.card+B.card=G.card := by
    exact Nat.add_comm _ _ |>.trans (G.card_filter_add_card_filter_not (fun Y => v∈Y))
  have ainc : W.card*P ≤ A.card*2^(n-5) := by
    apply card_mul_le_card_mul (fun (S Y : Finset α) => Y ⊆ S)
    · intro S hS
      obtain ⟨sub,s12,inj⟩ := core hS
      apply (up12 S (mem_sel.mpr ⟨sub.trans (erase_subset ..),s12,inj⟩)).trans (card_le_card ?_)
      intro Y hY
      obtain ⟨hy,ys⟩ := mem_filter.mp hY
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,fun h => notMem_erase v X (sub (ys h))⟩,ys⟩
    · intro Y hY
      have h := extensions_full (Y:=Y) labels capF
      rw [hg Y (mem_filter.mp hY).1] at h
      exact h
  have binc (Y : Finset α) (hY : Y∈G) : (W.filter (fun S => Y  ⊆  insert v S)).card  ≤ 
      if v∈Y then 2^(n-4) else 2^(n-5) := by
    have five := hg _ hY
    by_cases mem : v∈Y
    · simp only [mem,if_true]
      have incl : W.filter (fun S => Y  ⊆  insert v S)  ⊆  W.filter (Y.erase v  ⊆  ·) := by
        intro S hs
        obtain ⟨sw,sub⟩ := mem_filter.mp hs
        refine mem_filter.mpr ⟨sw,?_⟩
        intro t ht
        exact (mem_insert.mp (sub (mem_erase.mp ht).2)).resolve_left (mem_erase.mp ht).1
      have h := extensions_full (Y:=Y.erase v) labels capF
      rw [card_erase_of_mem mem,five] at h
      exact (card_le_card incl).trans h
    · simp only [mem,if_false]
      have incl : W.filter (fun S => Y  ⊆  insert v S)  ⊆  W.filter (Y  ⊆  ·) := by
        intro S hs
        obtain ⟨sw,sub⟩ := mem_filter.mp hs
        refine mem_filter.mpr ⟨sw,?_⟩
        intro t ht
        exact (mem_insert.mp (sub ht)).resolve_left (fun e => mem (e ▸ ht))
      have h := extensions_full (Y:=Y) labels capF
      rw [five] at h
      exact (card_le_card incl).trans h
  have each (S : Finset α) (hs : S∈W) : Q ≤ (G.filter (·  ⊆  insert v S)).card := by
    obtain ⟨sub,s12,inj⟩ := core hs
    have nv : v∉S := fun h => notMem_erase v X (sub h)
    have sx := sub.trans (erase_subset v X)
    apply up13 _ (mem_sel.mpr ⟨insert_subset hv sx,by rw [card_insert_of_notMem nv,s12],?_⟩)
    intro x hx y hy eq
    by_cases xeq : x=v
    · subst x
      exact (unique y ((insert_subset hv sx) hy) eq.symm).symm
    by_cases yeq : y=v
    · subst y
      exact unique x ((insert_subset hv sx) hx) eq
    exact inj ((mem_insert.mp hx).resolve_left xeq) ((mem_insert.mp hy).resolve_left yeq) eq
  have lower := sum_le_sum (s:=W) each
  have upper := sum_le_sum (s:=G) binc
  have e : (∑S∈W,(G.filter (·  ⊆  insert v S)).card) = ∑Y∈G,(W.filter (fun S => Y ⊆ insert v S)).card := by
    simp_rw [card_eq_sum_ones,sum_filter]
    exact sum_comm
  rw [e] at lower
  have cost : (∑Y∈G,if v∈Y then 2^(n-4) else 2^(n-5) : ℕ) = A.card*2^(n-5)+B.card*2^(n-4) := by
    rw [sum_ite]
    simp [A,B,Nat.add_comm]
  rw [cost] at upper
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,wc] at lower
  rw [wc] at ainc
  have five : (2:ℕ)^n=2^(n-5)*32 := by
    conv_lhs => rw [show n=(n-5)+5 by omega]
    rw [pow_add]
    rfl
  have four : (2:ℕ)^(n-4)=2^(n-5)*2 := by
    conv_lhs => rw [show n-4=(n-5)+1 by omega]
    rw [pow_succ]
  rw [five] at ainc lower
  rw [four] at upper
  have pos : 0<(2:ℕ)^(n-5) := pow_pos (by decide) _
  have xi : 2^(n-5)*(32*P)≤2^(n-5)*A.card := by
    convert ainc using 1 <;> ring
  have yi : 2^(n-5)*(32*Q)≤2^(n-5)*(A.card+2*B.card) := by
    calc
      _ = (2^(n-5)*32)*Q := by ring
      _ ≤ A.card*2^(n-5)+B.card*(2^(n-5)*2) := lower.trans upper
      _ = _ := by ring
  have x := Nat.le_of_mul_le_mul_left xi pos
  have y := Nat.le_of_mul_le_mul_left yi pos
  omega

end MagnitudeGrowth

open Classical EuclideanGeometry Erdos827 RectangularCircumradii ErdosFiftyNine
open ConicGrowth (sqCoord point_coord)
namespace GPMagnitude
theorem standard_odd {n P Q : ℕ} (hn : 5≤n) (lo : Floor n P) (hi : Floor (n+1) Q)
    (S : Finset Plane) (gp : InGeneralPosition (S:Set Plane)) (size : 2*n+1 ≤ S.card) (curve : ∀p∈S,p 0*p 1=1) :
    16*(P+Q) ≤ (distinctFives S).card := by
  classical
  obtain ⟨X,hXS,hX⟩ := exists_subset_card_eq size
  have cap : MagnitudeCounting.FiberCap sqCoord X := by
    intro r
    let F := X.filter (fun p => sqCoord p=r)
    by_cases non : F.Nonempty
    · obtain ⟨q,hq⟩ := non
      have bound : F ⊆ {q,point (-(q 0))} := by
        intro p hp
        obtain ⟨px,eq⟩ := mem_filter.mp hp
        have hh : (p 0)^2=(q 0)^2 := eq.trans (mem_filter.mp hq).2.symm
        have ep := point_coord (curve _ (hXS px))
        have eqQ := point_coord (curve _ (hXS (mem_filter.mp hq).1))
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
        · exact mem_insert.mpr (Or.inl (ep.symm.trans ((congrArg point h).trans eqQ)))
        · exact Finset.mem_insert_of_mem (mem_singleton.mpr (ep.symm.trans (congrArg point h)))
      exact (card_le_card bound).trans (card_le_two ..)
    · change F.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp non]
  have floor {j k : ℕ} (base : Floor j k) (T : Finset Plane) (ht : T∈MagnitudeCounting.sel sqCoord X j) :
      k ≤ ((distinctFives S).filter (· ⊆ T)).card := by
    obtain ⟨ts,tc,inj⟩ := MagnitudeCounting.mem_sel.mp ht
    exact base S T gp (ts.trans hXS) tc (fun p hp => curve p (hXS (ts hp))) inj
  exact MagnitudeGrowth.all_odd_pairs cap hX hn (distinctFives S) (fun Y hY => (mem_powersetCard.mp (mem_filter.mp hY).1).2)
    (floor lo) (floor hi)

theorem at_27_on_conic : QuadraticAt 27 1280 := by
  have f8 := eight_floor signed_eight
  have f9 : Floor 9 3 := next_floor (by decide : 5 ≤ 8) f8 (by
    intro m h;change 9*1 ≤ m*4 at h;omega)
  have f10 : Floor 10 6 := next_floor (by decide : 5 ≤ 9) f9 (by
    intro m h;change 10*3 ≤ m*5 at h;omega)
  have f11 : Floor 11 11 := next_floor (by decide : 5 ≤ 10) f10 (by
    intro m h;change 11*6 ≤ m*6 at h;omega)
  have f12 : Floor 12 19 := next_floor (by decide : 5 ≤ 11) f11 (by
    intro m h;change 12*11 ≤ m*7 at h;omega)
  have f13 : Floor 13 31 := next_floor (by decide : 5 ≤ 12) f12 (by
    intro m h;change 13*19 ≤ m*8 at h;omega)
  have f14 : Floor 14 49 := next_floor (by decide : 5 ≤ 13) f13 (by
    intro m h;change 14*31 ≤ m*9 at h;omega)
  exact quadratic_of_standard_at (standard_odd (by decide) f13 f14)

end GPMagnitude
