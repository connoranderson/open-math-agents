import EightCounterTable
import EightCounterBlock0
import EightCounterBlock1
import EightCounterBlock2
import EightCounterBlock3
import EightCounterBlock4
import EightCounterBlock5
import EightCounterBlock6
import EightCounterBlock7

/-! Every assignment of five indices to the eight magnitudes has two equal triple values. -/
namespace RectangularCircumradii.CounterEight

theorem clash (a b c d e : Fin 8) : ¬ (tags a b c d e).Nodup := by
  fin_cases a <;> fin_cases b
  · exact clash00 c d e
  · exact clash01 c d e
  · exact clash02 c d e
  · exact clash03 c d e
  · exact clash04 c d e
  · exact clash05 c d e
  · exact clash06 c d e
  · exact clash07 c d e
  · exact clash10 c d e
  · exact clash11 c d e
  · exact clash12 c d e
  · exact clash13 c d e
  · exact clash14 c d e
  · exact clash15 c d e
  · exact clash16 c d e
  · exact clash17 c d e
  · exact clash20 c d e
  · exact clash21 c d e
  · exact clash22 c d e
  · exact clash23 c d e
  · exact clash24 c d e
  · exact clash25 c d e
  · exact clash26 c d e
  · exact clash27 c d e
  · exact clash30 c d e
  · exact clash31 c d e
  · exact clash32 c d e
  · exact clash33 c d e
  · exact clash34 c d e
  · exact clash35 c d e
  · exact clash36 c d e
  · exact clash37 c d e
  · exact clash40 c d e
  · exact clash41 c d e
  · exact clash42 c d e
  · exact clash43 c d e
  · exact clash44 c d e
  · exact clash45 c d e
  · exact clash46 c d e
  · exact clash47 c d e
  · exact clash50 c d e
  · exact clash51 c d e
  · exact clash52 c d e
  · exact clash53 c d e
  · exact clash54 c d e
  · exact clash55 c d e
  · exact clash56 c d e
  · exact clash57 c d e
  · exact clash60 c d e
  · exact clash61 c d e
  · exact clash62 c d e
  · exact clash63 c d e
  · exact clash64 c d e
  · exact clash65 c d e
  · exact clash66 c d e
  · exact clash67 c d e
  · exact clash70 c d e
  · exact clash71 c d e
  · exact clash72 c d e
  · exact clash73 c d e
  · exact clash74 c d e
  · exact clash75 c d e
  · exact clash76 c d e
  · exact clash77 c d e

def colorTriple (g : Fin 5 → Fin 8) (i : Fin 10) : Nat :=
  color (g (firstIndex i)) (g (middleIndex i)) (g (lastIndex i))

theorem repeat_triple (g : Fin 5 → Fin 8) : ∃ i j : Fin 10, i≠j ∧ tripleValue (x ∘ g) i=tripleValue (x ∘ g) j := by
  have neg : ¬ Function.Injective (colorTriple g) := by
    intro inj
    apply clash (g 0) (g 1) (g 2) (g 3) (g 4)
    apply List.nodup_iff_injective_get.mpr
    intro i j eq
    have hk (a : Fin 10) : (tags (g 0) (g 1) (g 2) (g 3) (g 4)).get a = colorTriple g a := by fin_cases a <;> rfl
    exact inj ((hk i).symm.trans (eq.trans (hk j)))
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp neg
  refine ⟨i,j,ne,?_⟩
  change F (x _) (x _) (x _) = F (x _) (x _) (x _)
  rw [color_sound,color_sound]
  exact congrArg (fun k => field.val palette[k]!) e

theorem no_good (g : Fin 5 → Fin 8) : ¬ FiveGood (x ∘ g) := by
  obtain ⟨i,j,ne,eq⟩ := repeat_triple g
  exact fun good => ne (injective_tripleValue _ good eq)

end RectangularCircumradii.CounterEight
