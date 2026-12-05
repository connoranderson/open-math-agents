import ShapeReverse

open Finset
namespace ShapeLookup

private def edges5 := (univ : Finset (Fin 5)).powersetCard 2

private theorem in_table (M : Finset (Finset (Fin 5))) (edges : ∀x∈M,x.card=2) (k)
    (size : M.card=k) : M∈edges5.powersetCard k :=
  mem_powersetCard.mpr ⟨fun x hx => mem_powersetCard.mpr ⟨subset_univ _,edges x hx⟩,size⟩

private def first (M : Finset (Finset (Fin 5))) : Fin 5 :=
  ((List.finRange 5).find? fun x=>((univ : Finset (Fin 5)).filter (fun y=>{x,y}∈M)).card=1).getD 0

private def next (M : Finset (Finset (Fin 5))) (last current : Fin 5) : Fin 5 :=
  ((List.finRange 5).find? fun y=>y≠last ∧ {current,y}∈M).getD 0

private def a3 (M : Finset (Finset (Fin 5))) :=
  let a:=first M
  let b:=next M a a
  let c:=next M a b
  let d:=next M b c
  [a,b,c,d].Nodup ∧ M={{a,b},{b,c},{c,d}}

private def a4 (M : Finset (Finset (Fin 5))) :=
  let a:=first M
  let b:=next M a a
  let c:=next M a b
  let d:=next M b c
  let e:=next M c d
  [a,b,c,d,e].Nodup ∧ M={{a,b},{b,c},{c,d},{d,e}}

private instance (M) : Decidable (a3 M) := by unfold a3;dsimp only;infer_instance
private instance (M) : Decidable (a4 M) := by unfold a4;dsimp only;infer_instance

local instance : Decidable (∀M∈edges5.powersetCard 3,meetCount M=2 → a3 M) := Finset.decidableDforallFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table3 : ∀M∈edges5.powersetCard 3,meetCount M=2 → a3 M := by
  decide +kernel

local instance : Decidable (∀M∈edges5.powersetCard 4,linked M ∧ meetCount M=3 → a4 M) := Finset.decidableDforallFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table4 : ∀M∈edges5.powersetCard 4,linked M ∧ meetCount M=3 → a4 M := by
  decide +kernel

theorem three (M : Finset (Finset (Fin 5))) (edges : ∀x∈M,x.card=2) (size : M.card=3) :
    meetCount M=2 ↔ path3 M := by
  constructor
  · intro h
    exact ⟨_,_,_,_,table3 M (in_table M edges 3 size) h⟩
  · exact of_path3 M
theorem four (M : Finset (Finset (Fin 5))) (edges : ∀x∈M,x.card=2) (size : M.card=4) :
    linked M ∧ meetCount M=3 ↔ path4 M := by
  constructor
  · intro h
    exact ⟨_,_,_,_,_,table4 M (in_table M edges 4 size) h⟩
  · exact of_path4 M

end ShapeLookup
#print axioms ShapeLookup.three
#print axioms ShapeLookup.four
