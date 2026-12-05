import HexagonShellTable
import HeptagonShellTable

open Finset OMA.S_mo_511219
namespace PolygonShell

namespace Chart
variable {n N M : ℕ} (A : Chart n N M)
def shellCount (i : Fin N) (k : ℕ) := (univ.filter (fun j=>A.D i j=k)).card

theorem shell_eq (i : Fin N) (k : ℕ) : s n (A.vertex i) k=A.shellCount i k := by
  apply A.toCatalog.count_at
  intro j
  have hd:=A.verified i j
  exact ⟨fun h=>hd.2.symm.trans h.2,fun h=>⟨hd.1,hd.2.trans h⟩⟩

theorem strict_shells (bound : ℕ) (D_le : ∀i j,A.D i j≤bound)
    (verify : ∀i,∀k : Fin (bound+1),0<k.val → 0<A.shellCount i k.val →
      A.shellCount i (k.val-1)*A.shellCount i (k.val+1)<(A.shellCount i k.val)^2)
    (T : Tri n) (k : ℕ) (hk : 1≤k) (pos : 0<s n T k) :
    s n T (k-1)*s n T (k+1)<(s n T k)^2 := by
  obtain ⟨i,rfl⟩:=A.vertex_bijective.2 T
  simp only [A.shell_eq] at pos ⊢
  obtain ⟨j,hj⟩:=Finset.card_pos.mp pos
  have d : A.D i j=k:=(mem_filter.mp hj).2
  exact verify i ⟨k,by have:=D_le i j;omega⟩ hk pos
end Chart

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace Hexagon
open HexagonChart

theorem strict_shell (T : Tri 6) (k : ℕ) (hk : 1≤k) (pos : 0<s 6 T k) :
    s 6 T (k-1)*s 6 T (k+1)<(s 6 T k)^2 :=
  chart.strict_shells 4 (by decide) (by decide) T k hk pos

theorem strict_third (T : Tri 6) : s 6 T 2*s 6 T 4 < (s 6 T 3)^2 := by
  apply strict_shell T 3 (by decide)
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 T
  rw [chart.shell_eq]
  exact (by decide : ∀i,0<chart.shellCount i 3) i

#print axioms strict_shell
#print axioms strict_third
end Hexagon

namespace Heptagon
open HeptagonChart

theorem strict_shell (T : Tri 7) (k : ℕ) (hk : 1≤k) (pos : 0<s 7 T k) :
    s 7 T (k-1)*s 7 T (k+1)<(s 7 T k)^2 :=
  chart.strict_shells 5 (by decide) (by decide) T k hk pos

theorem strict_third (T : Tri 7) : s 7 T 2*s 7 T 4 < (s 7 T 3)^2 := by
  apply strict_shell T 3 (by decide)
  obtain ⟨i,rfl⟩:=chart.vertex_bijective.2 T
  rw [chart.shell_eq]
  exact (by decide : ∀i,0<chart.shellCount i 3) i

#print axioms strict_shell
#print axioms strict_third
end Heptagon
end PolygonShell
