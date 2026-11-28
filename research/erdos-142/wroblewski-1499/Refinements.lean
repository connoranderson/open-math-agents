import WeakSphere
import Tail

namespace Erdos142Refined
open Finset Erdos142Nroot Erdos142Sphere

/-- The split construction for two ordinary progression-free sets. -/
theorem pack_split {s t u v : ℕ} (hord : v≤u) (hs : Pack s u) (ht : Pack t v) :
    Pack (s+t) (2*u+v+1) := by
  classical
  obtain ⟨A,hA,hAu,ha⟩ := hs
  obtain ⟨B,hB,hBv,hb⟩ := ht
  let f : ℕ ↪ ℕ := ⟨fun x => 2*u+1+x,fun _ _ h => Nat.add_left_cancel h⟩
  have app (x : ℕ) : f x = 2*u+1+x := rfl
  have dis : Disjoint A (B.map f) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hz'
    have := hAu _ hz
    change 2*u+1+y≤u at this
    omega
  refine ⟨A ∪ B.map f,by rw [Finset.card_union_of_disjoint dis,Finset.card_map,hA,hB],?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · have := hAu _ h; omega
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
      change 2*u+1+y ≤ 2*u+v+1
      have := hBv _ hy; omega
  intro a h₁ b h₂ c h₃ eq
  rcases Finset.mem_union.mp h₁ with a₁|a₂ <;> rcases Finset.mem_union.mp h₂ with b₁|b₂ <;>
    rcases Finset.mem_union.mp h₃ with c₁|c₂
  · exact ha a₁ b₁ c₁ eq
  all_goals try obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp a₂
  all_goals try obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp b₂
  all_goals try obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp c₂
  all_goals simp only [app] at eq ⊢
  all_goals first | exact congrArg (fun z => 2*u+1+z) (hb hx hy hz (by omega)) | skip
  all_goals try have := hAu _ a₁
  all_goals try have := hAu _ b₁
  all_goals try have := hAu _ c₁
  all_goals try have := hBv _ hx
  all_goals try have := hBv _ hy
  all_goals try have := hBv _ hz
  all_goals omega

/-- The absolute-distance charge to an integer or half-integer top-digit center. -/
def slope (c x : ℕ) : ℕ := ((2*x-c)+(c-2*x))/2

theorem weak_checked (qs : List ℕ) (q e k w c : ℕ)
    (he : qs.all (fun u => decide (Even u)) = true)
    (h : ∀ a b t : Fin q, a.val+t.val=b.val+b.val →
      2*slope c b≤slope c a+slope c t ∧ (slope c a=slope c b → slope c b=slope c t → a=t))
    (hk : (∑ x∈range q, if slope c x≤e then (row qs e)[e-slope c x]'(by omega) else 0)=k)
    (hw : (q-1)*radix qs+(radix qs-1)/2≤w) : Pack k w := by
  apply weak_pack qs q e k w (slope c) he _ _ hk hw
  · intro a ha b hb t ht eq
    exact (h ⟨a,ha⟩ ⟨b,hb⟩ ⟨t,ht⟩ eq).1
  · intro a ha b hb t ht eq h₁ h₂
    exact congrArg Fin.val ((h ⟨a,ha⟩ ⟨b,hb⟩ ⟨t,ht⟩ eq).2 h₁ h₂)

end Erdos142Refined
#print axioms Erdos142Refined.pack_split
#print axioms Erdos142Refined.weak_checked
