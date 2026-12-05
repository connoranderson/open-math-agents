import Erdos827Bound.HealthyCore
/-! Singleton colors on chords and the total number of singleton incidences. -/
open Classical Finset LinkWedges EuclideanGeometry Erdos827 RectangularCircumradii CircumradiusColour FanStability
namespace ErdosThirtySeven
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

def singleColors (c : Finset α → κ) (X P : Finset α) :=
  (colors c X).filter (fun k => (edgesOn c X P k).card=1)

theorem singles_on_chord {c : Finset α → κ} {X P : Finset α} (cap : Erdos827Bound.PairCap c X)
    (sz : X.card=37) (hp : P∈X.powersetCard 2) :
    (singleColors c X P).card=1+(34-(orderedAt c X P).card) := by
  classical
  let V := (X.powersetCard 3).filter (P⊆·)
  let M := V\(orderedAt c X P).image Prod.fst
  have unmatched (T : Finset α) (ht : T∈V) : T∈M ↔ ∀U∈V,c U=c T → U=T := by
    constructor
    · intro tm U hu eq
      by_contra ne
      exact (mem_sdiff.mp tm).2 (mem_image.mpr ⟨(T,U),mem_filter.mpr
        ⟨mem_product.mpr ⟨ht,hu⟩,ne,eq.symm⟩,rfl⟩)
    · intro un
      refine mem_sdiff.mpr ⟨ht,?_⟩
      rintro hit
      obtain ⟨⟨Z,U⟩,hp,he⟩:=mem_image.mp hit
      change Z=T at he
      subst Z
      obtain ⟨p,ne,col⟩:=mem_filter.mp hp
      exact ne (un U (mem_product.mp p).2 col.symm)
  have inEdge (T : Finset α) (k : κ) : T∈edgesOn c X P k ↔ T∈V ∧ c T=k := by
    simp [V,edgesOn,and_assoc]
  have exactly (T : Finset α) (ht : T∈V) :
      T∈M ↔ (edgesOn c X P (c T)).card=1 := by
    rw [unmatched T ht]
    constructor
    · intro unique
      apply card_eq_one.mpr
      refine ⟨T,?_⟩
      ext U
      rw [inEdge,mem_singleton]
      exact ⟨fun h => unique U h.1 h.2,fun e=>by subst U;exact ⟨ht,rfl⟩⟩
    · intro size U hu eq
      obtain ⟨W,one⟩:=card_eq_one.mp size
      have x : T∈edgesOn c X P (c T) := (inEdge T _).mpr ⟨ht,rfl⟩
      have y : U∈edgesOn c X P (c T) := (inEdge U _).mpr ⟨hu,eq⟩
      rw [one,mem_singleton] at x y
      exact y.trans x.symm
  have eq : M.image c=singleColors c X P := by
    ext k
    constructor
    · intro hk
      obtain ⟨T,tm,rfl⟩:=mem_image.mp hk
      have tv := (mem_sdiff.mp tm).1
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp tv).1,(exactly T tv).mp tm⟩
    · intro hk
      obtain ⟨_,one⟩:=mem_filter.mp hk
      obtain ⟨T,ht⟩:=card_pos.mp (by omega : 0<(edgesOn c X P k).card)
      obtain ⟨tv,eq⟩:=(inEdge _ _).mp ht
      exact mem_image.mpr ⟨T,(exactly T tv).mpr (eq ▸ one),eq⟩
  have inj : Set.InjOn c (↑M:Set (Finset α)) := by
    intro T ht U hu he
    exact (unmatched U (mem_sdiff.mp hu).1).mp hu T (mem_sdiff.mp ht).1 he
  have h := chord_profile cap sz hp
  have e := congrArg Finset.card eq
  rw [card_image_of_injOn inj] at e
  obtain ⟨ub,tot⟩:=h
  change M.card+(orderedAt c X P).card=35 at tot
  omega

theorem total_chord_singles {X : Finset Plane} (sz : X.card=37) (gp : InGeneralPosition (X:Set Plane)) :
    (∑P∈X.powersetCard 2,(singleColors rad X P).card) = 666+deficiency X := by
  have e := sum_congr (s₁:=X.powersetCard 2) rfl (fun P hp=>singles_on_chord (CircumradiusColour.cap gp) sz hp)
  rw [sum_add_distrib,sum_const_nat (m:=1) (fun _ _ => rfl),card_powersetCard,sz] at e
  have raw := deficiency_identity (CircumradiusColour.cap gp) sz
  have defn := deficiency_eq gp sz
  have ident := Nat.add_right_cancel (raw.trans defn.symm)
  rw [ident] at e
  exact e

end ErdosThirtySeven
