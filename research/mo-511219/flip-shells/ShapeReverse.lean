import ShapeRelabel

open Finset
namespace ShapeLookup

variable {α : Type*} [DecidableEq α]

private def chain3 : Finset (Finset (Fin 4)) := {{0,1},{1,2},{2,3}}
private def chain4 : Finset (Finset (Fin 5)) := {{0,1},{1,2},{2,3},{3,4}}

private theorem chain3_count : meetCount chain3 = 2 := by decide
private theorem chain4_counts : linked chain4 ∧ meetCount chain4 = 3 := by decide

theorem of_path3 (M : Finset (Finset α)) : path3 M → meetCount M = 2 := by
  rintro ⟨a,b,c,d,nd,rfl⟩
  let f : Fin 4 ↪ α := ⟨[a,b,c,d].get, List.nodup_iff_injective_get.mp nd⟩
  have h := count_map f chain3
  simp only [chain3, map_insert, map_singleton, mapSet_apply] at h
  exact h.trans chain3_count

theorem of_path4 (M : Finset (Finset α)) : path4 M → linked M ∧ meetCount M = 3 := by
  rintro ⟨a,b,c,d,e,nd,rfl⟩
  let f : Fin 5 ↪ α := ⟨[a,b,c,d,e].get, List.nodup_iff_injective_get.mp nd⟩
  have linked := (linked_map f chain4).mpr chain4_counts.1
  have count := (count_map f chain4).trans chain4_counts.2
  simp only [chain4, map_insert, map_singleton, mapSet_apply] at linked count
  exact ⟨linked, count⟩

end ShapeLookup

#print axioms ShapeLookup.of_path3
#print axioms ShapeLookup.of_path4
