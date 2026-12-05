import Flip10Rows
import Flip10Metric
open Finset OMA.S_mo_511219 AssocCuts PolygonShell.FiniteCheck
namespace PolygonShell.Finite10
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
theorem row_ok (i : Fin 1430) : rowProp i := by
  have h:=all_caseRow i
  simpa only [caseRow,idx,zero_add,Nat.mod_eq_of_lt i.isLt] using h

def catalog : Catalog 10 1430 where
  row := row
  tri := fun i=>Catalog.from_test legal (row_valid (row_ok i).1)
  separate := by
    have mono : StrictMono (fun i=>key (row i)) := Fin.strictMono_iff_lt_succ.mpr (by
      rintro ⟨v,hv⟩
      have lt : v+1<1430 := by omega
      let x : Fin 1430 := ⟨v,by omega⟩
      have he := (row_ok x).2.1
      change key (row x)<key (row ⟨v+1,lt⟩)
      simpa only [x,dif_pos lt] using he)
    exact fun i j eq=>mono.injective (congrArg key eq)
  size_eq := by rw [show Nat.card (Tri 10)=catalan 8 from AssocEnum.triangulation_count 8,catalan_eq_centralBinom_div];decide

def rotate : Equiv.Perm (Fin 1430) where
  toFun:=rot
  invFun:=back
  left_inv:=fun i=>(row_ok i).2.2.2.2.1
  right_inv:=fun i=>(row_ok i).2.2.2.2.2.1
def reflect : Equiv.Perm (Fin 1430) where
  toFun:=ref
  invFun:=ref
  left_inv:=fun i=>(row_ok i).2.2.2.2.2.2.1
  right_inv:=fun i=>(row_ok i).2.2.2.2.2.2.1

theorem fourth (T : Tri 10) : s 10 T 3*s 10 T 5<s 10 T 4^2 := by
  obtain ⟨i,rfl⟩:=catalog.vertex_bijective.2 T
  have edges:=catalog.complete_neighbors (by decide) near (fun j=>(row_ok j).2.2.1) (fun j=>(row_ok j).2.2.2.1)
  have rotS:=catalog.shell_permute near edges rotate (fun j=>by rw [Finset.map_eq_image];exact (row_ok j).2.2.2.2.2.2.2.1)
  have refS:=catalog.shell_permute near edges reflect (fun j=>by rw [Finset.map_eq_image];exact (row_ok j).2.2.2.2.2.2.2.2.1)
  let r := (tag i).1
  have shift:=orbit_shell catalog rot ref rotS refS (rep r) i (tag i).2.1 (tag i).2.2 (row_ok i).2.2.2.2.2.2.2.2.2
  have good : metricProp r := by
    have h:=all_metricCase r
    simpa only [metricCase,zero_add,Nat.mod_eq_of_lt r.isLt] using h
  have metric:=catalog.single_metric near edges (rep r) (dist r) good.1
    (fun j=>good.2.1 j (mem_univ _)) (fun j=>good.2.2.1 j (mem_univ _))
  simp only [shift,catalog.shell_at (rep r) (dist r) metric]
  exact good.2.2.2
#print axioms fourth

end PolygonShell.Finite10
