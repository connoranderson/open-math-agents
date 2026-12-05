import JohnsonTable
open Finset JohnsonTable
namespace JohnsonNine

def weight (T : Finset (Fin 9)) : ℕ := ∑ x∈T, x.val
def lowers (T : Finset (Fin 9)) := ((univ : Finset (Fin 9)).powersetCard 3).filter
  (fun U => (T∩U).card=2 ∧ weight U < weight T)
def before (T : Finset (Fin 9)) := (univ : Finset (Fin 9)).filter fun z => ∀x∈T,z<x

set_option maxRecDepth 800000 in
set_option maxHeartbeats 6000000 in
theorem enum_all : (Finset.univ.image tri) = (univ : Finset (Fin 9)).powersetCard 3 := by decide +kernel

theorem enum_injective : Function.Injective tri := by
  have h : (univ.image tri).card = (univ : Finset (Fin 84)).card := by rw [enum_all,card_powersetCard];rfl
  exact fun i j hij => (card_image_iff.mp h) (mem_univ i) (mem_univ j) hij

set_option maxRecDepth 800000 in
set_option maxHeartbeats 10000000 in
theorem table_lowers_aux (i : Fin 84) : (lowers (tri i)).card = rows[i.val]!.edges := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 800000 in
set_option maxHeartbeats 2000000 in
theorem table_before (i : Fin 84) : (before (tri i)).card = rows[i.val]!.quads := by
  fin_cases i <;> decide +kernel

end JohnsonNine
