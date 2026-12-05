import Erdos827Bound.PairLabels
import Erdos827Bound.FullTransversals
/-! Quantitative transfer of an eleven-subset lower bound via a full-pair transversal. -/
open Finset
namespace MagnitudeGrowth
open MagnitudeCounting
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

theorem grow {S : Finset α} (G : Finset (Finset α)) (hg : ∀Y∈G,Y.card=5)
    {k n : ℕ} (hn : 5 ≤ n) (cover : ∀T∈S.powersetCard n,k ≤ (G.filter (·  ⊆  T)).card) :
    S.card.choose n*k  ≤  (G.filter (·  ⊆  S)).card * (S.card-5).choose (n-5) := by
  classical
  rw [← card_powersetCard]
  apply card_mul_le_card_mul (fun (T Y : Finset α) => Y ⊆ T)
  · intro T hT
    apply (cover T hT).trans (card_le_card ?_)
    intro Y hY
    obtain ⟨hy,sub⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,sub.trans (mem_powersetCard.mp hT).1⟩,sub⟩
  · intro Y hY
    obtain ⟨hy,sub⟩ := mem_filter.mp hY
    have five := hg _ hy
    change ((S.powersetCard n).filter (Y ⊆ ·)).card  ≤  _
    rw [card_filter_powersetCard_subset Y S n sub (by omega),five]

private theorem extend_one {g : α → κ} {X : Finset α} (G : Finset (Finset α))
    (hg : ∀Y∈G,Y.card=5) {n k b : ℕ} (hn : 5 ≤ n)
    (base : ∀T∈sel g X n,k ≤ (G.filter (·  ⊆  T)).card)
    (rounding : ∀ m : ℕ,(n+1).choose n*k  ≤  m*(n+1-5).choose (n-5) → b ≤ m)
    {S : Finset α} (sub : S ⊆ X) (sz : S.card=n+1) (inj : Set.InjOn g (↑S:Set α)) :
    b ≤ (G.filter (·  ⊆  S)).card := by
  apply rounding
  have inc := grow G hg hn (S:=S) (fun T ht => by
    obtain ⟨ts,tC⟩ := mem_powersetCard.mp ht
    exact base T (mem_sel.mpr ⟨ts.trans sub,tC,inj.mono (coe_subset.mpr ts)⟩))
  rwa [sz] at inc

/-- Iterating integer double-counting from n to n+1 distinct labels. -/
theorem next_floor {g : α → κ} {X : Finset α} (G : Finset (Finset α))
    (hg : ∀Y∈G,Y.card=5) {n k b : ℕ} (hn : 5 ≤ n)
    (base : ∀T∈sel g X n,k ≤ (G.filter (·  ⊆  T)).card)
    (rounding : ∀ m : ℕ,(n+1).choose n*k  ≤  m*(n+1-5).choose (n-5) → b ≤ m) :
    ∀T∈sel g X (n+1),b ≤ (G.filter (·  ⊆  T)).card := by
  intro T hT
  obtain ⟨sub,sz,inj⟩ := mem_sel.mp hT
  exact extend_one G hg hn base rounding sub sz inj

private theorem solo {g : α → κ} {X : Finset α} (cap : FiberCap g X) (sz : X.card=25) :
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

theorem twentyfive_floor {g : α → κ} {X : Finset α} (cap : FiberCap g X) (sz : X.card=25)
    (G : Finset (Finset α)) (hg : ∀Y∈G,Y.card=5) {k P Q : ℕ}
    (base : ∀T∈sel g X 11,k ≤ (G.filter (·  ⊆  T)).card)
    (step12 : ∀m : ℕ,12*k ≤ 7*m → P ≤ m) (step13 : ∀m : ℕ,13*P ≤ 8*m → Q ≤ m) :
    16*(P+Q)  ≤  G.card := by
  classical
  obtain ⟨v,hv,unique⟩ := solo cap sz
  let Z := X.erase v
  have sizeZ : Z.card=2*12 := by dsimp [Z];rw [card_erase_of_mem hv,sz]
  have capZ : FiberCap g Z := fun r => (card_le_card (filter_subset_filter _ (erase_subset ..))).trans (cap r)
  obtain ⟨f,capF,labels,coarse⟩ := pair_labels capZ sizeZ
  let W := sel f Z 12
  have wc : W.card=4096 := full_pair_count capF sizeZ labels
  have core {S : Finset α} (hS : S∈W) : S ⊆ Z ∧ S.card=12 ∧ Set.InjOn g (↑S:Set α) := by
    obtain ⟨zs,card,inj⟩ := mem_sel.mp hS
    exact ⟨zs,card,fun x hx y hy eq => inj hx hy (coarse x (zs hx) y (zs hy) eq)⟩
  let A := G.filter (fun Y => v∉Y)
  let B := G.filter (fun Y => v∈Y)
  have split : A.card+B.card=G.card := by
    exact Nat.add_comm _ _ |>.trans (G.card_filter_add_card_filter_not (fun Y => v∈Y))
  have up12 : ∀T∈sel g X 12,P ≤ (G.filter (·  ⊆  T)).card :=
    next_floor G hg (by decide : 5 ≤ 11) base (fun m h => step12 m (by change 12*k ≤ m*7 at h; omega))
  have up13 : ∀T∈sel g X 13,Q ≤ (G.filter (·  ⊆  T)).card :=
    next_floor G hg (by decide : 5 ≤ 12) up12 (fun m h => step13 m (by change 13*P ≤ m*8 at h; omega))
  have ainc : W.card*P ≤ A.card*128 := by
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
      if v∈Y then 256 else 128 := by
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
  have cost : (∑Y∈G,if v∈Y then 256 else 128 : ℕ) = A.card*128+B.card*256 := by
    rw [sum_ite]
    simp [A,B,Nat.add_comm]
  rw [cost] at upper
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,wc] at lower
  rw [wc] at ainc
  omega

end MagnitudeGrowth
