import ConnectedModel
import LocalShellStats

open Classical Finset OMA.S_mo_511219 AssocFar AssocMarked PolygonShell
namespace AssocCuts.FaceModel
variable {n m : ℕ} {T : Tri n} {U : Tri m} {f : Diag m ↪ Diag n} (model : FaceModel T U f)

include model in
theorem residual_eq {R : Finset (Diag m)} (sub : R ⊆ U.val) (k : ℕ) :
    residual T (R.map f) k = residual U R k := by
  simpa only [profile,PowerSeries.coeff_mk] using congrArg (fun p : PowerSeries ℕ => PowerSeries.coeff k p) (model.prof R sub)

private noncomputable def edges {s : ℕ} (V : Tri s) (X : Finset (Diag s)) := (conflictPairs V).filter (·⊆X)

private def interacts {s : ℕ} (V : Tri s) (X : Finset (Diag s)) :=
  ∃a∈X,∃b∈X,Crosses (replacement V a) (replacement V b)

private theorem edges_as {s : ℕ} {V : Tri s} {X : Finset (Diag s)} (sub : X⊆V.val) :
    edges V X=(X.powersetCard 2).filter (interacts V) := by
  ext P
  simp only [edges,conflictPairs,mem_filter,mem_powersetCard,interacts]
  exact ⟨fun h =>⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h=>⟨⟨⟨h.1.1.trans sub,h.1.2⟩,h.2⟩,h.1.1⟩⟩

include model in
private theorem map_interacts {X : Finset (Diag m)} (sub : X⊆U.val) :
    interacts T (X.map f) ↔ interacts U X := by
  constructor
  · rintro ⟨a,ha,b,hb,c⟩
    obtain ⟨x,hx,rfl⟩:=mem_map.mp ha
    obtain ⟨y,hy,rfl⟩:=mem_map.mp hb
    exact ⟨x,hx,y,hy,(model.conflicts x (sub hx) y (sub hy)).mp c⟩
  · rintro ⟨x,hx,y,hy,c⟩
    exact ⟨_,mem_map_of_mem _ hx,_,mem_map_of_mem _ hy,(model.conflicts x (sub hx) y (sub hy)).mpr c⟩

include model in
private theorem map_edges {X : Finset (Diag m)} (sub : X⊆U.val) :
    edges T (X.map f)=(edges U X).map (mapEmbedding f).toEmbedding := by
  have image_sub : X.map f⊆T.val := by
    intro x hx;obtain ⟨p,hp,rfl⟩:=mem_map.mp hx;exact model.inside p (sub hp)
  rw [edges_as image_sub,edges_as sub,powersetCard_map,filter_map]
  apply congrArg _
  apply filter_congr
  intro p hp
  exact model.map_interacts ((mem_powersetCard.mp hp).1.trans sub)

include model in
theorem h_eq {X : Finset (Diag m)} (sub : X⊆U.val) : h T (X.map f)=h U X := by
  have eq:=congrArg Finset.card (model.map_edges sub)
  exact eq.trans (card_map ..)

private theorem union_mapped {α β : Type*} [DecidableEq α] [DecidableEq β] (g : α ↪ β) (P : Finset (Finset α)) :
    (P.map (mapEmbedding g).toEmbedding).biUnion id=(P.biUnion id).map g := by
  ext y
  constructor
  · intro h
    obtain ⟨q,hq,hy⟩:=mem_biUnion.mp h
    obtain ⟨s,hs,rfl⟩:=mem_map.mp hq
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    exact mem_map_of_mem _ (mem_biUnion.mpr ⟨s,hs,hx⟩)
  · intro h
    obtain ⟨x,hx,rfl⟩:=mem_map.mp h
    obtain ⟨s,hs,xs⟩:=mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨_,mem_map_of_mem _ hs,mem_map_of_mem _ xs⟩

private theorem matching_inside {s : ℕ} (V : Tri s) (X : Finset (Diag s)) :
    matching V X=(((edges V X).powersetCard 2).filter (fun P=>P.biUnion id=X)).card := by
  apply congrArg Finset.card
  ext P
  simp only [mem_filter,mem_powersetCard]
  constructor
  · intro h
    refine ⟨⟨?_,h.1.2⟩,h.2⟩
    intro e he
    exact mem_filter.mpr ⟨h.1.1 he,fun x hx=> h.2 ▸ mem_biUnion.mpr ⟨e,he,hx⟩⟩
  · exact fun h=>⟨⟨fun _ he=>(mem_filter.mp (h.1.1 he)).1,h.1.2⟩,h.2⟩

include model in
theorem matching_eq {X : Finset (Diag m)} (sub : X⊆U.val) : matching T (X.map f)=matching U X := by
  rw [matching_inside T,matching_inside U,model.map_edges sub,powersetCard_map,filter_map,card_map]
  apply congrArg Finset.card
  apply filter_congr
  intro p _
  change ((p.map (mapEmbedding f).toEmbedding).biUnion id=X.map f) ↔ _
  rw [union_mapped,map_inj]

include model in
theorem tripleCorrection_eq {X : Finset (Diag m)} (sub : X⊆U.val) :
    tripleCorrection T (X.map f)=tripleCorrection U X := by
  unfold tripleCorrection
  rw [model.residual_eq sub,model.h_eq sub]

include model in
theorem totalCorrection_eq {X : Finset (Diag m)} (sub : X⊆U.val) :
    totalCorrection T (X.map f)=totalCorrection U X := by
  classical
  simp only [totalCorrection,powersetCard_map,sum_map]
  apply sum_congr rfl
  intro p hp
  have ps := (mem_powersetCard.mp hp).1.trans sub
  change (if 2≤h T (p.map f) then tripleCorrection T (p.map f) else 0) = _
  rw [model.h_eq ps,model.tripleCorrection_eq ps]

end AssocCuts.FaceModel
#print axioms AssocCuts.FaceModel.h_eq
#print axioms AssocCuts.FaceModel.matching_eq
#print axioms AssocCuts.FaceModel.totalCorrection_eq
