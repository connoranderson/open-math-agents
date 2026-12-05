import ShapeLookupDefs
import Mathlib.Data.Finset.Preimage
open Finset
namespace ShapeLookup

noncomputable def relCount {α : Type*} [DecidableEq α] (R : α→α→Prop) (S : Finset α) : ℕ := by
  classical exact ((S.powersetCard 2).filter (fun P=>∃a∈P,∃b∈P,R a b)).card

def relLinked {α : Type*} [DecidableEq α] (R : α→α→Prop) (S : Finset α) :=
  S.Nonempty ∧ ∀L∈S.powerset,L.Nonempty → (S\L).Nonempty → ∃a∈L,∃b∈S\L,R a b

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem relCount_map (f : α ↪ β) (P : α→α→Prop) (Q : β→β→Prop) (imp : ∀x y,Q (f x) (f y) ↔ P x y) (S : Finset α) :
    relCount Q (S.map f)=relCount P S := by
  classical
  simp only [relCount,powersetCard_map,filter_map,card_map]
  apply congrArg Finset.card
  apply filter_congr
  intro E _
  change (∃a∈E.map f,∃b∈E.map f,Q a b) ↔ _
  constructor
  · rintro ⟨_,a,_,b,h⟩
    obtain ⟨x,hx,rfl⟩:=mem_map.mp a
    obtain ⟨y,hy,rfl⟩:=mem_map.mp b
    exact ⟨x,hx,y,hy,(imp x y).mp h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨_,mem_map_of_mem _ hx,_,mem_map_of_mem _ hy,(imp x y).mpr h⟩

theorem relLinked_map (f : α ↪ β) (P : α→α→Prop) (Q : β→β→Prop) (imp : ∀x y,Q (f x) (f y) ↔ P x y) (S : Finset α) :
    relLinked Q (S.map f) ↔ relLinked P S := by
  classical
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨map_nonempty.mp ne,?_⟩
    intro L sub nl nr
    have eq : S.map f\L.map f=(S\L).map f := (Finset.map_sdiff S L).symm
    obtain ⟨_,a,_,b,c⟩:=h _ (mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp sub))) nl.map (eq ▸ nr.map)
    rw [eq] at b
    obtain ⟨x,hx,rfl⟩:=mem_map.mp a
    obtain ⟨y,hy,rfl⟩:=mem_map.mp b
    exact ⟨x,hx,y,hy,(imp x y).mp c⟩
  · rintro ⟨ne,h⟩
    refine ⟨ne.map,?_⟩
    intro L sub nl nr
    obtain ⟨X,x,rfl⟩:=subset_map_iff.mp (mem_powerset.mp sub)
    rw [←Finset.map_sdiff] at nr ⊢
    obtain ⟨a,ha,b,hb,c⟩:=h X (mem_powerset.mpr x) (map_nonempty.mp nl) (map_nonempty.mp nr)
    exact ⟨_,mem_map_of_mem _ ha,_,mem_map_of_mem _ hb,(imp a b).mpr c⟩

def overlap (a b : Finset α) := a≠b ∧ (a∩b).Nonempty

theorem count_rel (M : Finset (Finset α)) : meetCount M=relCount overlap M := by
  classical
  unfold meetCount relCount
  apply congrArg Finset.card
  apply filter_congr
  intro P _
  rfl

theorem linked_rel (M : Finset (Finset α)) : linked M ↔ relLinked overlap M := by
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro L hm l r
    obtain ⟨a,ha,b,hb,t⟩:=h L hm l r
    exact ⟨a,ha,b,hb,fun eq=>(mem_sdiff.mp hb).2 (eq ▸ ha),t⟩
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro L hm l r
    obtain ⟨a,ha,b,hb,_,t⟩:=h L hm l r
    exact ⟨a,ha,b,hb,t⟩

abbrev mapSet (f : α ↪ β) : Finset α ↪ Finset β := (mapEmbedding f).toEmbedding

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem mapSet_apply (f : α ↪ β) (P : Finset α) : mapSet f P=P.map f := rfl

theorem overlap_map (f : α ↪ β) (x y : Finset α) : overlap (x.map f) (y.map f) ↔ overlap x y := by
  exact and_congr (not_congr (Finset.map_inj (f:=f))) (by rw [←map_inter,map_nonempty])

theorem count_map (f : α ↪ β) (M : Finset (Finset α)) : meetCount (M.map (mapSet f))=meetCount M := by
  rw [count_rel,count_rel]
  exact relCount_map _ _ _ (overlap_map f) M

theorem linked_map (f : α ↪ β) (M : Finset (Finset α)) : linked (M.map (mapSet f)) ↔ linked M := by
  rw [linked_rel,linked_rel]
  exact relLinked_map _ _ _ (overlap_map f) M

omit [DecidableEq α] [DecidableEq β] in
private theorem covered_map (f : α ↪ β) {M : Finset (Finset α)} (P : Finset β) (h : P∈M.map (mapSet f)) {x : β} (hx : x∈P) :
    ∃a,f a=x := by
  obtain ⟨p,_,rfl⟩:=mem_map.mp h
  obtain ⟨a,_,eq⟩:=mem_map.mp hx
  exact ⟨_,eq⟩

theorem path3_map (f : α ↪ β) (M : Finset (Finset α)) : path3 (M.map (mapSet f)) ↔ path3 M := by
  classical
  constructor
  · rintro ⟨a,b,c,d,nd,eq⟩
    obtain ⟨a₀,ha⟩:=covered_map f (M:=M) {a,b} (by rw [eq];simp) (by simp : a∈({a,b}:Finset β))
    obtain ⟨b₀,hb⟩:=covered_map f (M:=M) {b,c} (by rw [eq];simp) (by simp : b∈({b,c}:Finset β))
    obtain ⟨c₀,hc⟩:=covered_map f (M:=M) {c,d} (by rw [eq];simp) (by simp : c∈({c,d}:Finset β))
    obtain ⟨d₀,hd⟩:=covered_map f (M:=M) {c,d} (by rw [eq];simp) (by simp : d∈({c,d}:Finset β))
    subst_vars
    refine ⟨a₀,b₀,c₀,d₀,(List.nodup_map_iff f.injective).mp (show ([a₀,b₀,c₀,d₀].map f).Nodup from nd),?_⟩
    apply (Finset.map_inj (f:=mapSet f)).mp
    simpa only [map_insert,map_singleton,mapSet_apply] using eq
  · rintro ⟨a,b,c,d,nd,rfl⟩
    refine ⟨f a,f b,f c,f d,nd.map f.injective,?_⟩
    simp only [map_insert,map_singleton,mapSet_apply]

theorem path4_map (f : α ↪ β) (M : Finset (Finset α)) : path4 (M.map (mapSet f)) ↔ path4 M := by
  classical
  constructor
  · rintro ⟨a,b,c,d,e,nd,eq⟩
    obtain ⟨a₀,ha⟩:=covered_map f (M:=M) {a,b} (by rw [eq];simp) (by simp : a∈({a,b}:Finset β))
    obtain ⟨b₀,hb⟩:=covered_map f (M:=M) {b,c} (by rw [eq];simp) (by simp : b∈({b,c}:Finset β))
    obtain ⟨c₀,hc⟩:=covered_map f (M:=M) {c,d} (by rw [eq];simp) (by simp : c∈({c,d}:Finset β))
    obtain ⟨d₀,hd⟩:=covered_map f (M:=M) {d,e} (by rw [eq];simp) (by simp : d∈({d,e}:Finset β))
    obtain ⟨e₀,he⟩:=covered_map f (M:=M) {d,e} (by rw [eq];simp) (by simp : e∈({d,e}:Finset β))
    subst_vars
    refine ⟨a₀,b₀,c₀,d₀,e₀,(List.nodup_map_iff f.injective).mp (show ([a₀,b₀,c₀,d₀,e₀].map f).Nodup from nd),?_⟩
    apply (Finset.map_inj (f:=mapSet f)).mp
    simpa only [map_insert,map_singleton,mapSet_apply] using eq
  · rintro ⟨a,b,c,d,e,nd,rfl⟩
    refine ⟨f a,f b,f c,f d,f e,nd.map f.injective,?_⟩
    simp only [map_insert,map_singleton,mapSet_apply]

end ShapeLookup
#print axioms ShapeLookup.path4_map
