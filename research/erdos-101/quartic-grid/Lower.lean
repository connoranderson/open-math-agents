import FourLines

namespace Erdos101Quartic
open Finset

def Quad.third (q : Quad) := q.a*q.b*q.c+q.a*q.b*q.d+q.a*q.c*q.d+q.b*q.c*q.d
def Quad.fourth (q : Quad) := q.a*q.b*q.c*q.d

theorem realize (q : Quad) : q.onQuarticLine (-(q.sum:ℝ)) (q.cross:ℝ) 0 0 := by
  refine ⟨q.third,-(q.fourth:ℝ),?_⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> dsimp [polynomial4,Quad.sum,Quad.cross,Quad.third,Quad.fourth] <;> push_cast <;> ring

noncomputable def sortQuad (t : Finset ℕ) : Quad :=
  if h : t.card=4 then
    let e := t.orderEmbOfFin h
    ⟨e 0,e 1,e 2,e 3⟩
  else ⟨0,0,0,0⟩

theorem sorted_pin (t : Finset ℕ) (h : t.card=4) (i : Fin 4) :
    (sortQuad t).pin i=t.orderEmbOfFin h i := by
  fin_cases i <;> simp [sortQuad,h,Quad.pin]

theorem sorted_order (t : Finset ℕ) (h : t.card=4) : (sortQuad t).ordered := by
  simp only [sortQuad,dif_pos h,Quad.ordered]
  exact ⟨(t.orderEmbOfFin h).strictMono (by decide : (0:Fin 4)<1),
         (t.orderEmbOfFin h).strictMono (by decide : (1:Fin 4)<2),
         (t.orderEmbOfFin h).strictMono (by decide : (2:Fin 4)<3)⟩

theorem recover_sorted (t : Finset ℕ) (h : t.card=4) :
    Set.range (sortQuad t).pin=(t : Set ℕ) := by
  rw [← t.range_orderEmbOfFin h]
  exact congrArg Set.range (funext (sorted_pin t h))

/-- On a consecutive grid there is a monic quartic with at least the indicated
number of different collinear quadruples. -/
theorem grid_lower (n : ℕ) : ∃ (A B : ℝ) (Q : Finset Quad),
    (n.choose 4)/((4*n+1)*(6*n^2+1))≤Q.card ∧
    ∀ q∈Q, q.ordered ∧ (∀ i : Fin 4, q.pin i∈range n) ∧ q.onQuarticLine A B 0 0 := by
  classical
  let F := (range n).powersetCard 4
  let U := F.image sortQuad
  let bins := range (4*n+1) ×ˢ range (6*n^2+1)
  let key (q : Quad) := (q.sum,q.cross)
  have inj : Set.InjOn sortQuad (F : Set (Finset ℕ)) := by
    intro s hs t ht same
    exact Finset.coe_injective ((recover_sorted s (mem_powersetCard.mp hs).2).symm.trans
      ((congrArg (fun q : Quad => Set.range q.pin) same).trans (recover_sorted t (mem_powersetCard.mp ht).2)))
  have size : U.card=n.choose 4 := by simp [U,F,card_image_of_injOn inj]
  have coords {q : Quad} (hq : q∈U) : q.ordered ∧ ∀ i : Fin 4, q.pin i∈range n := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨sub,h4⟩ := mem_powersetCard.mp ht
    exact ⟨sorted_order t h4,fun i => sub (sorted_pin t h4 i ▸ t.orderEmbOfFin_mem h4 i)⟩
  have maps (q : Quad) (hq : q∈U) : key q∈bins := by
    have bnd (i : Fin 4) : q.pin i≤n := (mem_range.mp ((coords hq).2 i)).le
    have ha : q.a≤n := by simpa [Quad.pin] using bnd 0
    have hb : q.b≤n := by simpa [Quad.pin] using bnd 1
    have hc : q.c≤n := by simpa [Quad.pin] using bnd 2
    have hd : q.d≤n := by simpa [Quad.pin] using bnd 3
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr; change q.a+q.b+q.c+q.d<4*n+1; omega
    · apply mem_range.mpr
      change q.a*q.b+q.a*q.c+q.a*q.d+q.b*q.c+q.b*q.d+q.c*q.d<6*n^2+1
      nlinarith only [Nat.mul_le_mul ha hb,Nat.mul_le_mul ha hc,Nat.mul_le_mul ha hd,
        Nat.mul_le_mul hb hc,Nat.mul_le_mul hb hd,Nat.mul_le_mul hc hd]
  obtain ⟨k,_hk,hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps
    (show bins.Nonempty from ⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩)
    (show bins.card*(U.card/bins.card)≤U.card by exact Nat.mul_div_le _ _)
  refine ⟨-(k.1:ℝ),k.2,U.filter (fun q => key q=k),?_,?_⟩
  · simpa [size,bins] using hcard
  · intro q hq
    obtain ⟨hu,he⟩ := mem_filter.mp hq
    obtain rfl := he
    exact ⟨(coords hu).1,(coords hu).2,realize q⟩

end Erdos101Quartic

#print axioms Erdos101Quartic.grid_lower
