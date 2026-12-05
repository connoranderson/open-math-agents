import WedgeShape
open Finset
set_option linter.unusedSectionVars false
namespace LinkWedges
variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

abbrev liftEmb (e : α ↪ β) := (Finset.mapEmbedding e).toEmbedding

@[simp] theorem liftEmb_apply (e : α ↪ β) (s : Finset α) : liftEmb e s = s.map e := rfl

@[simp] theorem support_map (e : α ↪ β) (p : Finset (Finset α)) :
    support (p.map (liftEmb e)) = (support p).map e := by
  ext x
  simp only [support,mem_biUnion,mem_map,id_eq,liftEmb_apply]
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,hx⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact ⟨i,⟨s,hs,hi⟩,rfl⟩
  · rintro ⟨i,⟨s,hs,hi⟩,rfl⟩
    exact ⟨s.map e,⟨s,hs,rfl⟩,mem_map.mpr ⟨i,hi,rfl⟩⟩

omit [DecidableEq κ] in
@[simp] theorem mono_map (c : Finset β → κ) (e : α ↪ β) (p : Finset (Finset α)) :
    Mono c (p.map (liftEmb e)) ↔ Mono (fun s => c (s.map e)) p := by
  simp [Mono]

theorem samePairs_map (c : Finset β → κ) (e : α ↪ β) (X : Finset α) (k : ℕ) :
    samePairs c (X.map e) k = (samePairs (fun s => c (s.map e)) X k).map (liftEmb (liftEmb e)) := by
  classical
  unfold samePairs
  rw [powersetCard_map,powersetCard_map,filter_map]
  apply Finset.map_inj.mpr
  apply filter_congr
  intro p hp
  change Mono c (p.map (liftEmb e)) ∧ (support (p.map (liftEmb e))).card=k ↔ _
  simp

theorem neighbors_map (c : Finset β → κ) (e : α ↪ β) (X T : Finset α) :
    neighbors c (X.map e) (T.map e) =
      (neighbors (fun s => c (s.map e)) X T).map (liftEmb e) := by
  classical
  unfold neighbors
  rw [powersetCard_map,filter_map]
  apply Finset.map_inj.mpr
  apply filter_congr
  intro U hU
  rw [samePairs_map]
  have he : ({T.map e,U.map e} : Finset (Finset β)) = ({T,U} : Finset (Finset α)).map (liftEmb e) := by simp
  change (U.map e ≠ T.map e ∧ {T.map e,U.map e} ∈ _) ↔ _
  rw [he]
  change (U.map e ≠ T.map e ∧ liftEmb (liftEmb e) {T,U} ∈ (samePairs _ X 4).map (liftEmb (liftEmb e))) ↔ _
  rw [Finset.mem_map']
  simp only [ne_eq,Finset.map_inj]

theorem flags_map (c : Finset β → κ) (e : α ↪ β) (X : Finset α) :
    flags c (X.map e) = (flags (fun s => c (s.map e)) X).map
      ((liftEmb e).prodMap (liftEmb (liftEmb e))) := by
  classical
  unfold flags
  rw [powersetCard_map,powersetCard_map,← prodMap_map_product,filter_map]
  apply Finset.map_inj.mpr
  apply filter_congr
  rintro ⟨T,p⟩ _
  change p.map (liftEmb e) ⊆ neighbors c (X.map e) (T.map e) ↔ _
  rw [neighbors_map,map_subset_map]

noncomputable def enum {Q : Finset α} {n : ℕ} (h : Q.card=n) : Fin n ↪ α :=
  (Q.equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Q))

theorem map_enum {Q : Finset α} {n : ℕ} (h : Q.card=n) :
    (univ : Finset (Fin n)).map (enum h) = Q := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ((Q.equivFinOfCardEq h).symm i).property
  · intro hx
    apply mem_map.mpr
    exact ⟨Q.equivFinOfCardEq h ⟨x,hx⟩,mem_univ _,by simp [enum]⟩

end LinkWedges
