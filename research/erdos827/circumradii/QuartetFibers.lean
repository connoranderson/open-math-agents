import QuartetPacking

open Finset MagnitudeCounting
namespace HyperbolaQuartets
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

def fiber (g : α→κ) (T : Finset α) (u : κ) := T.filter (fun x=>g x=u)
def singles (g : α→κ) (T : Finset α) := T.filter (fun x=>(fiber g T (g x)).card=1)

omit [DecidableEq α] in
theorem singles_card (g : α→κ) (T : Finset α) (cap : FiberCap g T) :
    (singles g T).card=2*(T.image g).card-T.card := by
  classical
  have fx : ∀u∈T.image g,(fiber g T u).card+(fiber g (singles g T) u).card=2 := by
    intro u hu
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
    have pos : 0<(fiber g T (g x)).card:=card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have bd : (fiber g T (g x)).card≤2:=cap _
    by_cases one : (fiber g T (g x)).card=1
    · have eq : fiber g (singles g T) (g x)=fiber g T (g x) := by
        ext y
        constructor
        · intro hy;obtain ⟨ys,eq⟩:=mem_filter.mp hy
          exact mem_filter.mpr ⟨(mem_filter.mp ys).1,eq⟩
        · intro hy;obtain ⟨yt,eq⟩:=mem_filter.mp hy
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨yt,eq ▸ one⟩,eq⟩
      rw [eq,one]
    · have eq : fiber g (singles g T) (g x)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨ys,e⟩:=mem_filter.mp hy
        exact one (e ▸ (mem_filter.mp ys).2)
      rw [eq,card_empty];omega
  have sumT : T.card=∑u∈T.image g,(fiber g T u).card:=
    card_eq_sum_card_fiberwise (f:=g) (fun _ h=>mem_image_of_mem g h)
  have sumS : (singles g T).card=∑u∈T.image g,(fiber g (singles g T) u).card:=
    card_eq_sum_card_fiberwise (f:=g) (fun _ h=>mem_image_of_mem g (mem_filter.mp h).1)
  have both : T.card+(singles g T).card=(T.image g).card*2 := by
    rw [sumT,sumS,←sum_add_distrib,sum_congr rfl fx];simp
  omega

omit [DecidableEq α] in
theorem singles_inj (g : α→κ) (T : Finset α) : Set.InjOn g (singles g T) := by
  intro x hx y hy eq
  obtain ⟨xt,one⟩:=mem_filter.mp hx
  obtain ⟨yt,_⟩:=mem_filter.mp hy
  have a : x∈fiber g T (g x):=mem_filter.mpr ⟨xt,rfl⟩
  have b : y∈fiber g T (g x):=mem_filter.mpr ⟨yt,eq.symm⟩
  obtain ⟨z,e⟩:=card_eq_one.mp one
  rw [e,mem_singleton] at a b
  exact a.trans b.symm
end HyperbolaQuartets
