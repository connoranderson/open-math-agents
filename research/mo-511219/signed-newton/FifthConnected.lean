import FourthQuarticLower
import FifthSplit
import FifthFour
import OctagonTransfer
import FourthFivePaths
import FourthDoubleFork
import FourthForks
open Classical Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.Fifth

theorem quintic_bound {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (size : S.card=5) :
    quintic T S≤(if linked T S ∧ h T S=4 then 14 else 0)+(if linked T S ∧ h T S=6 then 2 else 0) := by
  classical
  rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,labels,model⟩|cut
  · obtain rfl : m=8 := by omega
    have linkedS : linked T S:=labels ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all (by decide) U)
    simp only [linkedS,true_and]
    simp only [←labels,quintic_map model (Subset.rfl),model.h_eq (Subset.rfl)]
    exact Octagon.upper U
  · rw [quintic_split hn T S sub size cut]
    split <;> split <;> decide

theorem delay_bound {n : ℕ} (hn : 3≤n) (T : Tri n) (S : Finset (Diag n)) (sub : S⊆T.val) (size : S.card=4) :
    nextWeight T S≤(if linked T S ∧ h T S=3 then 4 else 0)+(if linked T S ∧ h T S=4 then 2 else 0) := by
  classical
  rcases face_dichotomy n hn T S sub (card_pos.mp (by omega)) with ⟨m,U,f,dim,labels,model⟩|cut
  · obtain rfl : m=7 := by omega
    have linkedS : linked T S:=labels ▸ model.map_linked (Subset.rfl) (AssocDual.linked_all (by decide) U)
    simp only [linkedS,true_and]
    simp only [←labels,nextWeight_map model (Subset.rfl),model.h_eq (Subset.rfl)]
    exact heptagon_delay U
  · rw [nextWeight_split hn T S sub size cut]
    split <;> split <;> decide

theorem sum_connected {n : ℕ} (T : Tri n) (r j : ℕ) (v : ℤ) :
    (∑S∈T.val.powersetCard r,if linked T S ∧ h T S=j then v else 0)=v*(connectedClass T r j:ℤ) := by
  classical
  rw [←sum_filter];simp [connectedClass,mul_comm]

theorem sum_quintic_classes {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (∑S∈T.val.powersetCard 5,quintic T S)≤14*(connectedClass T 5 4:ℤ)+2*connectedClass T 5 6 := by
  have eq:=sum_le_sum (s:=T.val.powersetCard 5) (fun S hs=>quintic_bound hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2)
  rw [sum_add_distrib,sum_connected,sum_connected] at eq
  exact eq

theorem sum_quintic {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (∑S∈T.val.powersetCard 5,quintic T S)≤28*(fourPaths T:ℤ)+2*tripleClass T 3 := by
  have eq:=sum_quintic_classes hn T
  have p:=five_paths_le hn T
  have b:=double_forks_le hn T
  omega

theorem sum_next {n : ℕ} (hn : 3≤n) (T : Tri n) :
    (∑S∈T.val.powersetCard 4,nextWeight T S)≤4*(fourPaths T:ℤ)+12*tripleClass T 3 := by
  have eq:=sum_le_sum (s:=T.val.powersetCard 4) (fun S hs=>delay_bound hn T S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2)
  rw [sum_add_distrib,sum_connected,sum_connected] at eq
  change _≤4*(fourPaths T:ℤ)+2*connectedClass T 4 4 at eq
  have b:=four_forks_le hn T
  omega

end PolygonShell.Fifth
#print axioms PolygonShell.Fifth.sum_quintic
#print axioms PolygonShell.Fifth.sum_next
