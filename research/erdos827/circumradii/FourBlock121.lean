import FourChoiceCore
import FourLabels00
import FourLabels01
import FourLabels02
import FourLabels03
import FourLabels04
import FourLabels05
import FourLabels06
import FourLabels07
import FourLabels08
import FourLabels09
import FourLabels10
import FourLabels11
import FourLabels12
import FourLabels13
import FourLabels14
import FourLabels15
import FourLabels16
import FourLabels17
import FourLabels18
import FourLabels19
import FourLabels20
import FourLabels21
import FourLabels22
import FourLabels23
import FourLabels24
import FourLabels25
import FourLabels26
import FourLabels27
import FourLabels28
import FourLabels29
import FourLabels30
import FourLabels31
import FourLabels32
import FourLabels33
import FourLabels34
import FourLabels35
import FourLabels36
import FourLabels37
import FourLabels38
import FourLabels39
import FourLabels40
import FourLabels42
import FourLabels43
import FourLabels44

/-! Conditional deductions for the seven-point chord proof, block 122. -/
open SevenDirections.Certified
namespace SevenDirections.Checked.B121

variable {G : Type*} [AddCommGroup G]

structure Inputs (G : Type*) [AddCommGroup G] : Prop where
  cL0 : ∀ m : Model G, W0 m → W8 m → W122 m → False
  cL1 : ∀ m : Model G, W0 m → W6 m → False
  cL20 : ∀ m : Model G, W0 m → W8 m → W125 m → False
  cL18 : ∀ m : Model G, W0 m → W62 m → W139 m → False
  cL280 : ∀ m : Model G, W0 m → W7 m → W34 m → W82 m → False
  cL28 : ∀ m : Model G, W0 m → W7 m → W25 m → W44 m → W64 m → False
  cL243 : ∀ m : Model G, W0 m → W7 m → W27 m → W70 m → W185 m → False
  cL25 : ∀ m : Model G, W0 m → W7 m → W28 m → W63 m → W99 m → False
  cL277 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W99 m → W138 m → False
  cL68 : ∀ m : Model G, W0 m → W7 m → W28 m → W65 m → W120 m → W161 m → False
  cL51 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W34 m → W63 m → W120 m → False
  cL50 : ∀ m : Model G, W0 m → W7 m → W14 m → W26 m → W35 m → W63 m → W120 m → False
  cL199 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W142 m → False
  cL329 : ∀ m : Model G, W0 m → W7 m → W28 m → W123 m → False
  cL573 : ∀ m : Model G, W0 m → W62 m → W130 m → W161 m → False
  cL360 : ∀ m : Model G, W0 m → W7 m → W16 m → W83 m → W123 m → False
  cL324 : ∀ m : Model G, W0 m → W7 m → W16 m → W123 m → W142 m → False
  cL408 : ∀ m : Model G, W0 m → W7 m → W45 m → W100 m → W125 m → False
  cL488 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W46 m → W65 m → False
  cL499 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W141 m → W156 m → False
  cL354 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W98 m → W120 m → False
  cL617 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W79 m → W141 m → False
  cL328 : ∀ m : Model G, W0 m → W7 m → W16 m → W81 m → W123 m → W138 m → False
  cL542 : ∀ m : Model G, W0 m → W7 m → W26 m → W32 m → W46 m → W99 m → False
  cL604 : ∀ m : Model G, W0 m → W7 m → W28 m → W35 m → W67 m → W120 m → False
  cL507 : ∀ m : Model G, W0 m → W8 m → W14 m → W29 m → W69 m → W127 m → False
  cL437 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W98 m → W140 m → False
  cL393 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W64 m → W69 m → W127 m → False
  cL746 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W125 m → False
  cL753 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W160 m → False
  cL821 : ∀ m : Model G, W0 m → W7 m → W28 m → W71 m → W142 m → False
  cL823 : ∀ m : Model G, W0 m → W7 m → W29 m → W44 m → W128 m → False
  cL806 : ∀ m : Model G, W0 m → W7 m → W47 m → W122 m → W140 m → False
  cL820 : ∀ m : Model G, W0 m → W8 m → W67 m → W123 m → W142 m → False
  cL718 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W97 m → False
  cL719 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W47 m → W126 m → False
  cL748 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W66 m → W82 m → False
  cL803 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W69 m → W185 m → False
  cL742 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W120 m → W158 m → False
  cL827 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W43 m → W99 m → False
  cL832 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W83 m → W100 m → False
  cL715 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W31 m → W79 m → False
  cL804 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W35 m → W79 m → False
  cL733 : ∀ m : Model G, W0 m → W7 m → W14 m → W42 m → W71 m → W130 m → False
  cL817 : ∀ m : Model G, W0 m → W7 m → W14 m → W47 m → W71 m → W127 m → False
  cL809 : ∀ m : Model G, W0 m → W7 m → W14 m → W122 m → W126 m → W184 m → False
  cL716 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W42 m → W124 m → False
  cL717 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W45 m → W159 m → False
  cL734 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W96 m → W131 m → False
  cL759 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W47 m → W129 m → False
  cL731 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W130 m → False
  cL736 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W96 m → W120 m → False
  cL721 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W126 m → False
  cL737 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W126 m → False
  cL805 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W67 m → W126 m → False
  cL781 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W121 m → W141 m → False
  cL773 : ∀ m : Model G, W0 m → W7 m → W16 m → W31 m → W65 m → W161 m → False
  cL775 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W81 m → W123 m → False
  cL764 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W123 m → W157 m → False
  cL831 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W124 m → W129 m → False
  cL728 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W64 m → W121 m → False
  cL730 : ∀ m : Model G, W0 m → W7 m → W16 m → W43 m → W70 m → W131 m → False
  cL779 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W80 m → W123 m → False
  cL789 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W126 m → False
  cL740 : ∀ m : Model G, W0 m → W7 m → W16 m → W65 m → W124 m → W130 m → False
  cL762 : ∀ m : Model G, W0 m → W7 m → W16 m → W66 m → W142 m → W159 m → False
  cL756 : ∀ m : Model G, W0 m → W7 m → W16 m → W67 m → W83 m → W131 m → False
  cL765 : ∀ m : Model G, W0 m → W7 m → W16 m → W69 m → W127 m → W159 m → False
  cL810 : ∀ m : Model G, W0 m → W7 m → W16 m → W70 m → W131 m → W159 m → False
  cL808 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W81 m → W156 m → False
  cL732 : ∀ m : Model G, W0 m → W7 m → W26 m → W46 m → W100 m → W125 m → False
  cL772 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W100 m → W161 m → False
  cL771 : ∀ m : Model G, W0 m → W7 m → W26 m → W64 m → W127 m → W158 m → False
  cL725 : ∀ m : Model G, W0 m → W7 m → W26 m → W68 m → W100 m → W125 m → False
  cL726 : ∀ m : Model G, W0 m → W7 m → W26 m → W69 m → W100 m → W125 m → False
  cL824 : ∀ m : Model G, W0 m → W7 m → W26 m → W71 m → W120 m → W159 m → False
  cL747 : ∀ m : Model G, W0 m → W7 m → W27 m → W47 m → W65 m → W130 m → False
  cL744 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W126 m → W185 m → False
  cL745 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W129 m → W185 m → False
  cL811 : ∀ m : Model G, W0 m → W7 m → W27 m → W65 m → W141 m → W184 m → False
  cL826 : ∀ m : Model G, W0 m → W7 m → W28 m → W44 m → W65 m → W129 m → False
  cL774 : ∀ m : Model G, W0 m → W7 m → W28 m → W67 m → W125 m → W184 m → False
  cL780 : ∀ m : Model G, W0 m → W7 m → W28 m → W68 m → W125 m → W184 m → False
  cL798 : ∀ m : Model G, W0 m → W7 m → W28 m → W125 m → W143 m → W182 m → False
  cL825 : ∀ m : Model G, W0 m → W7 m → W29 m → W46 m → W124 m → W128 m → False
  cL778 : ∀ m : Model G, W0 m → W7 m → W29 m → W101 m → W141 m → W160 m → False
  cL768 : ∀ m : Model G, W0 m → W7 m → W32 m → W46 m → W70 m → W124 m → False
  cL830 : ∀ m : Model G, W0 m → W7 m → W33 m → W42 m → W67 m → W122 m → False
  cL797 : ∀ m : Model G, W0 m → W7 m → W33 m → W66 m → W101 m → W125 m → False
  cL786 : ∀ m : Model G, W0 m → W7 m → W34 m → W43 m → W67 m → W124 m → False
  cL802 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W124 m → W129 m → False
  cL720 : ∀ m : Model G, W0 m → W7 m → W34 m → W47 m → W124 m → W182 m → False
  cL777 : ∀ m : Model G, W0 m → W7 m → W34 m → W129 m → W159 m → W185 m → False
  cL834 : ∀ m : Model G, W0 m → W7 m → W46 m → W98 m → W120 m → W160 m → False
  cL763 : ∀ m : Model G, W0 m → W8 m → W16 m → W61 m → W82 m → W183 m → False
  cL743 : ∀ m : Model G, W0 m → W8 m → W16 m → W65 m → W100 m → W120 m → False
  cL790 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W121 m → W141 m → False
  cL812 : ∀ m : Model G, W0 m → W8 m → W16 m → W66 m → W141 m → W184 m → False
  cL757 : ∀ m : Model G, W0 m → W8 m → W17 m → W63 m → W139 m → W184 m → False
  cL738 : ∀ m : Model G, W0 m → W8 m → W17 m → W65 m → W100 m → W156 m → False
  cL741 : ∀ m : Model G, W0 m → W8 m → W35 m → W47 m → W126 m → W183 m → False
  cL801 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W45 m → W101 m → False
  cL758 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W34 m → W65 m → W124 m → False
  cL727 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W35 m → W65 m → W124 m → False
  cL800 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W45 m → W65 m → W98 m → False
  cL787 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W45 m → W65 m → W127 m → False
  cL791 : ∀ m : Model G, W0 m → W7 m → W14 m → W28 m → W42 m → W83 m → W158 m → False
  cL799 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W69 m → W79 m → W130 m → False
  cL750 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W129 m → W140 m → False
  cL751 : ∀ m : Model G, W0 m → W7 m → W14 m → W29 m → W122 m → W130 m → W140 m → False
  cL796 : ∀ m : Model G, W0 m → W7 m → W14 m → W31 m → W70 m → W122 m → W127 m → False
  cL792 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W141 m → W161 m → False
  cL770 : ∀ m : Model G, W0 m → W7 m → W15 m → W25 m → W35 m → W130 m → W139 m → False
  cL769 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W32 m → W65 m → W79 m → False
  cL814 : ∀ m : Model G, W0 m → W7 m → W15 m → W27 m → W83 m → W97 m → W124 m → False
  cL761 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W63 m → W100 m → False
  cL793 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W33 m → W65 m → W70 m → False
  cL729 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W61 m → W120 m → W142 m → False
  cL760 : ∀ m : Model G, W0 m → W7 m → W16 m → W26 m → W66 m → W129 m → W139 m → False
  cL754 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W124 m → W159 m → False
  cL755 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W43 m → W124 m → W160 m → False
  cL767 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W44 m → W124 m → W127 m → False
  cL735 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W65 m → W101 m → W120 m → False
  cL752 : ∀ m : Model G, W0 m → W7 m → W16 m → W27 m → W124 m → W127 m → W157 m → False
  cL784 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W44 m → W61 m → W120 m → False
  cL795 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W61 m → W98 m → W125 m → False
  cL788 : ∀ m : Model G, W0 m → W7 m → W16 m → W28 m → W65 m → W124 m → W139 m → False
  cL782 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W33 m → W67 m → W121 m → False
  cL785 : ∀ m : Model G, W0 m → W7 m → W16 m → W29 m → W64 m → W121 m → W143 m → False
  cL815 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W65 m → W127 m → W157 m → False
  cL794 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W66 m → W129 m → W139 m → False
  cL819 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W69 m → W100 m → W127 m → False
  cL835 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W43 m → W82 m → W129 m → False
  cL807 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W45 m → W67 m → W130 m → False
  cL822 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W66 m → W98 m → W129 m → False
  cL829 : ∀ m : Model G, W0 m → W16 m → W33 m → W67 m → W121 m → W131 m → False
  cL828 : ∀ m : Model G, W0 m → W7 m → W16 m → W33 m → W67 m → W122 m → W131 m → False
  cL766 : ∀ m : Model G, W0 m → W7 m → W16 m → W35 m → W45 m → W65 m → W124 m → False
  cL783 : ∀ m : Model G, W0 m → W7 m → W16 m → W42 m → W61 m → W82 m → W120 m → False
  cL813 : ∀ m : Model G, W0 m → W7 m → W16 m → W47 m → W79 m → W123 m → W141 m → False
  cL818 : ∀ m : Model G, W0 m → W7 m → W16 m → W80 m → W101 m → W129 m → W141 m → False
  cL739 : ∀ m : Model G, W0 m → W8 m → W17 m → W65 m → W100 m → W120 m → W157 m → False
  cL749 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W43 m → W65 m → W98 m → False
  cL776 : ∀ m : Model G, W0 m → W7 m → W14 m → W33 m → W42 m → W67 m → W83 m → W140 m → False
  cL816 : ∀ m : Model G, W0 m → W7 m → W16 m → W32 m → W69 m → W96 m → W127 m → W158 m → False
  ct9400 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W31 m → W38 m → W65 m → W66 m → W81 m → W98 m → W124 m → W127 m → W185 m → False

structure Outputs (G : Type*) [AddCommGroup G] : Prop where
  ct9463 : ∀ m : Model G, W0 m → W7 m → W14 m → W27 m → W65 m → W124 m → False
  ct9475 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W27 m → W37 m → W65 m → W87 m → W124 m → False
  ct9480 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W37 m → W49 m → W65 m → W75 m → W88 m → W107 m → W124 m → W132 m → W165 m → W190 m → False
  ct9484 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W27 m → W37 m → W49 m → W54 m → W65 m → W75 m → W88 m → W107 m → W124 m → W133 m → W190 m → False
  ct9485 : ∀ m : Model G, W0 m → W7 m → W15 m → W20 m → W37 m → W49 m → W57 m → W75 m → W88 m → W133 m → W144 m → False

theorem t9401 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h65 : W65 m) (h66 : W66 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL725 (r505 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) (Seeds.swap_last h20) h40 (Seeds.swap_last h127))
    (fun h21 => ctx.cL726 (r505 m) (Seeds.swap_last h14) (Seeds.swap_last h66) (Seeds.swap_last h31) (Seeds.swap_first h21) h40 (Seeds.swap_last h127))
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL727 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 (Seeds.swap_last h23) h124 h65)

theorem t9402 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h41 : W41 m) (h65 : W65 m) (h66 : W66 m) (h124 : W124 m) (h127 : W127 m) (h136 : W136 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL727 (r1 m) h0 h7 h20 h27 h41 h65 h124)
    (fun h21 => ctx.cL408 (r199 m) (Seeds.swap_last h66) (Seeds.swap_last h14) (Seeds.swap_first h21) h41 (Seeds.swap_first h127))
    (fun h22 => ctx.cL731 (r1 m) h0 h7 h22 h27 h65 h136)
    (fun h23 => ctx.cL732 (r199 m) (Seeds.swap_last h66) (Seeds.swap_last h14) h0 h23 h41 (Seeds.swap_first h127))

theorem t9403 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h65 : W65 m) (h66 : W66 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch22 m
    (fun h132 => ctx.cL728 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) h132 h7 h65)
    (fun h133 => ctx.cL1 (r1001 m) h127 h133)
    (fun h134 => ctx.cL729 (r253 m) h31 (Seeds.swap_last h0) h41 h66 h14 (Seeds.swap_last (Seeds.swap_first h127)) (Seeds.swap_last h134))
    (fun h135 => ctx.cL730 (r2320 m) (Seeds.swap_first h127) (Seeds.swap_first h135) (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h66) (Seeds.swap_first h14))
    (fun h136 => t9402 ctx m h0 h7 h14 h27 h41 h65 h66 h124 h127 h136)
    (fun h137 => ctx.cL1 (r2785 m) (Seeds.swap_last h41) h137)

theorem t9404 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h185 : W185 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.ct9400 m h0 h7 h14 h27 h31 h38 h65 h66 h81 h98 h124 h127 h185)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9401 ctx m h0 h7 h14 h27 h31 h40 h65 h66 h124 h127)
    (fun h41 => t9403 ctx m h0 h7 h14 h27 h31 h41 h65 h66 h124 h127)

theorem t9405 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h138 : W138 m) : False :=
  branch30 m
    (fun h180 => ctx.cL0 (r927 m) (Seeds.swap_last h138) h127 (Seeds.swap_last h180))
    (fun h181 => ctx.cL1 (r1857 m) (Seeds.swap_last h124) h181)
    (fun h182 => ctx.cL0 (r543 m) h98 (Seeds.swap_last h66) (Seeds.swap_first h182))
    (fun h183 => ctx.cL20 (r927 m) (Seeds.swap_last h138) h127 (Seeds.swap_first h183))
    (fun h184 => ctx.cL720 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h14 (Seeds.swap_last h47) h65 h184)
    (fun h185 => t9404 ctx m h0 h7 h14 h27 h31 h65 h66 h81 h98 h124 h127 h185)

theorem t9406 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h66 : W66 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => t9405 ctx m h0 h7 h14 h27 h31 h47 h65 h66 h81 h98 h124 h127 h138)
    (fun h139 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h140 => ctx.cL733 (r126 m) h7 h0 (Seeds.swap_last h14) h66 h47 h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL0 (r129 m) h7 (Seeds.swap_last h14) h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t9407 (ctx : Inputs G) (m : Model G) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h180 : W180 m) (h188 : W188 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r317 m) (Seeds.swap_last h31) h108)
    (fun h109 => ctx.cL1 (r545 m) h98 h109)
    (fun h110 => ctx.cL735 (r2461 m) (Seeds.swap_first h180) (Seeds.swap_last h65) h188 (Seeds.swap_last h70) (Seeds.swap_first h98) h110 (Seeds.swap_last h81))
    (fun h111 => ctx.cL736 (r2461 m) (Seeds.swap_first h180) (Seeds.swap_last h65) h188 (Seeds.swap_last h70) h111 (Seeds.swap_last h81))
    (fun h112 => ctx.cL354 (r2461 m) (Seeds.swap_first h180) (Seeds.swap_last h65) h188 (Seeds.swap_last h70) (Seeds.swap_last h112) (Seeds.swap_last h81))
    (fun h113 => ctx.cL18 (r3893 m) (Seeds.swap_last (Seeds.swap_first h70)) (Seeds.swap_last h113) h188)

theorem t9408 (ctx : Inputs G) (m : Model G) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h92 : W92 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) (h180 : W180 m) (h190 : W190 m) : False :=
  branch34 m
    (fun h204 => ctx.cL737 (r1743 m) h180 (Seeds.swap_last h124) h190 (Seeds.swap_first h127) (Seeds.swap_first h140) h204)
    (fun h205 => ctx.cL738 (r1929 m) h70 (Seeds.swap_last h81) h92 (Seeds.swap_last h65) h190 (Seeds.swap_first h205))
    (fun h206 => ctx.cL1 (r2849 m) (Seeds.swap_last h190) h206)
    (fun h207 => ctx.cL739 (r1929 m) h70 (Seeds.swap_last h81) h92 (Seeds.swap_last h65) h190 (Seeds.swap_first h98) (Seeds.swap_first h207))
    (fun h208 => ctx.cL740 (r1743 m) h180 (Seeds.swap_last h124) h190 (Seeds.swap_first h140) (Seeds.swap_first h157) h208)
    (fun h209 => ctx.cL741 (r2573 m) (Seeds.swap_last h65) (Seeds.swap_last h190) h98 (Seeds.swap_first h209) (Seeds.swap_first h81) h92)

theorem t9409 (ctx : Inputs G) (m : Model G) (h14 : W14 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) (h180 : W180 m) (h190 : W190 m) : False :=
  branch15 m
    (fun h90 => ctx.cL277 (r1533 m) (Seeds.swap_first h90) h70 h81 (Seeds.swap_last h65) (Seeds.swap_first h190) h98)
    (fun h91 => ctx.cL1 (r509 m) (Seeds.swap_last h14) h91)
    (fun h92 => t9408 ctx m h65 h70 h81 h92 h98 h124 h127 h140 h157 h180 h190)
    (fun h93 => ctx.cL1 (r1931 m) h70 h93)
    (fun h94 => ctx.cL742 (r2461 m) (Seeds.swap_first h180) (Seeds.swap_last h65) h190 (Seeds.swap_last h70) (Seeds.swap_last h81) (Seeds.swap_last h94))
    (fun h95 => ctx.cL743 (r1929 m) h70 (Seeds.swap_last h81) (Seeds.swap_last h95) (Seeds.swap_last h65) h190 (Seeds.swap_first h98))

theorem t9410 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) (h127 : W127 m) (h191 : W191 m) : False :=
  branch22 m
    (fun h132 => ctx.cL744 (r1 m) h0 h7 h27 h65 h132 h191)
    (fun h133 => ctx.cL1 (r1001 m) h127 h133)
    (fun h134 => ctx.cL20 (r3179 m) (Seeds.swap_last (Seeds.swap_first h124)) h191 h134)
    (fun h135 => ctx.cL745 (r1 m) h0 h7 h27 h65 h135 h191)
    (fun h136 => ctx.cL0 (r3179 m) (Seeds.swap_last (Seeds.swap_first h124)) h191 (Seeds.swap_last h136))
    (fun h137 => ctx.cL243 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h7 h137 (Seeds.swap_last h191))

theorem t9411 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) (h180 : W180 m) : False :=
  branch31 m
    (fun h186 => ctx.cL1 (r1745 m) h180 h186)
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => t9407 ctx m h31 h65 h70 h81 h98 h180 h188)
    (fun h189 => ctx.cL1 (r2573 m) (Seeds.swap_last h65) h189)
    (fun h190 => t9409 ctx m h14 h65 h70 h81 h98 h124 h127 h140 h157 h180 h190)
    (fun h191 => t9410 ctx m h0 h7 h27 h65 h124 h127 h191)

theorem t9412 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h140 : W140 m) (h157 : W157 m) : False :=
  branch30 m
    (fun h180 => t9411 ctx m h0 h7 h14 h27 h31 h65 h70 h81 h98 h124 h127 h140 h157 h180)
    (fun h181 => ctx.cL1 (r1857 m) (Seeds.swap_last h124) h181)
    (fun h182 => ctx.cL1 (r1971 m) (Seeds.swap_last h70) h182)
    (fun h183 => ctx.cL20 (r1239 m) h140 (Seeds.swap_last h127) (Seeds.swap_last (Seeds.swap_first h183)))
    (fun h184 => ctx.cL0 (r1239 m) h140 (Seeds.swap_last h127) (Seeds.swap_first h184))
    (fun h185 => ctx.cL243 m h0 h7 h27 h70 h185)

theorem t9413 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h70 : W70 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch23 m
    (fun h138 => ctx.cL734 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h138 h70)
    (fun h139 => ctx.cL1 (r1161 m) (Seeds.swap_last h139) (Seeds.swap_last h157))
    (fun h140 => t9412 ctx m h0 h7 h14 h27 h31 h65 h70 h81 h98 h124 h127 h140 h157)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL0 (r129 m) h7 (Seeds.swap_last h14) h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t9414 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) (h157 : W157 m) : False :=
  branch11 m
    (fun h66 => t9406 ctx m h0 h7 h14 h27 h31 h47 h65 h66 h81 h98 h124 h127 h157)
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL1 (r537 m) (Seeds.swap_last h68) h98)
    (fun h69 => ctx.cL0 (r2415 m) (Seeds.swap_first h69) (Seeds.swap_last h65) h81)
    (fun h70 => t9413 ctx m h0 h7 h14 h27 h31 h65 h70 h81 h98 h124 h127 h157)
    (fun h71 => ctx.cL20 (r3135 m) (Seeds.swap_first h81) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h71)))

theorem t9415 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1041 m) (Seeds.swap_last h127) (Seeds.swap_last h156))
    (fun h157 => t9414 ctx m h0 h7 h14 h27 h31 h47 h65 h81 h98 h124 h127 h157)
    (fun h158 => ctx.cL20 (r1011 m) (Seeds.swap_last h27) h158 h98)
    (fun h159 => ctx.cL20 (r3387 m) (Seeds.swap_last h47) (Seeds.swap_last (Seeds.swap_first h159)) (Seeds.swap_last h31))
    (fun h160 => ctx.cL746 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h160 h98 (Seeds.swap_last h47))
    (fun h161 => ctx.cL1 (r3387 m) (Seeds.swap_last h47) h161)

theorem t9416 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h98 : W98 m) (h124 : W124 m) : False :=
  branch21 m
    (fun h126 => ctx.cL719 m h0 h7 h14 h27 h47 h126)
    (fun h127 => t9415 ctx m h0 h7 h14 h27 h31 h47 h65 h81 h98 h124 h127)
    (fun h128 => ctx.cL0 (r3 m) h0 h14 h128)
    (fun h129 => ctx.cL20 (r481 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => ctx.cL747 m h0 h7 h27 h47 h65 h130)
    (fun h131 => ctx.cL20 (r3 m) h0 h14 h131)

theorem t9417 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h47 : W47 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL718 m h0 h7 h14 h27 h47 h97)
    (fun h98 => t9416 ctx m h0 h7 h14 h27 h31 h47 h65 h81 h98 h124)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r4083 m) (Seeds.swap_first h47) (Seeds.swap_last (Seeds.swap_first h100)) (Seeds.swap_last h27))
    (fun h101 => ctx.cL1 (r3363 m) h47 h101)

theorem t9418 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h81 : W81 m) (h124 : W124 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_first h42) h65)
    (fun h43 => ctx.cL717 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 h43 h81)
    (fun h44 => ctx.cL1 (r483 m) h14 h44)
    (fun h45 => ctx.cL329 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h81 (Seeds.swap_last h14) (Seeds.swap_first h45))
    (fun h46 => ctx.cL488 m h0 h7 h14 h27 h46 h65)
    (fun h47 => t9417 ctx m h0 h7 h14 h27 h31 h47 h65 h81 h124)

theorem t9419 (ctx : Inputs G) (m : Model G) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h43 : W43 m) (h50 : W50 m) (h101 : W101 m) : False :=
  branch9 m
    (fun h54 => ctx.cL542 (r119 m) (Seeds.swap_last h54) h50 h43 h31 h27 (Seeds.swap_first h101))
    (fun h55 => ctx.cL1 (r485 m) h14 h55)
    (fun h56 => ctx.cL0 (r2177 m) (Seeds.swap_first h31) h41 h56)
    (fun h57 => ctx.cL750 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) h41 (Seeds.swap_last (Seeds.swap_first h101)) h43 h57 h50)
    (fun h58 => ctx.cL751 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) h41 (Seeds.swap_last (Seeds.swap_first h101)) h43 h58 h50)
    (fun h59 => ctx.cL20 (r2177 m) (Seeds.swap_first h31) h41 h59)

theorem t9420 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h50 : W50 m) (h101 : W101 m) (h124 : W124 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => ctx.cL1 (r609 m) h38 h50)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL488 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 h50 h124)
    (fun h41 => t9419 ctx m h14 h27 h31 h41 h43 h50 h101)

theorem t9421 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h38 : W38 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h72 : W72 m) (h82 : W82 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r225 m) (Seeds.swap_last h72) (Seeds.swap_last h84))
    (fun h85 => ctx.cL752 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h65 h72 h85)
    (fun h86 => ctx.cL753 (r2475 m) (Seeds.swap_last (Seeds.swap_first h69)) h184 (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h101)) h86)
    (fun h87 => ctx.cL754 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h51 h65 h87)
    (fun h88 => ctx.cL755 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h51 h65 h88)
    (fun h89 => ctx.cL756 (r1697 m) h69 (Seeds.swap_first h72) (Seeds.swap_last h65) h82 (Seeds.swap_last (Seeds.swap_first h89)) (Seeds.swap_last (Seeds.swap_first h101)))

theorem t9422 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h38 : W38 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch12 m
    (fun h72 => t9421 ctx m h0 h7 h27 h38 h51 h65 h69 h72 h82 h101 h184)
    (fun h73 => ctx.cL721 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h65 h73)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL757 (r1100 m) h51 (Seeds.swap_last h27) h7 h38 (Seeds.swap_first h65) (Seeds.swap_first h76))
    (fun h77 => ctx.cL731 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h124 h77)

theorem t9423 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h43 : W43 m) (h51 : W51 m) (h69 : W69 m) (h90 : W90 m) (h101 : W101 m) : False :=
  branch9 m
    (fun h54 => ctx.cL0 (r835 m) (Seeds.swap_last (Seeds.swap_first h54)) h21 (Seeds.swap_last h90))
    (fun h55 => ctx.cL1 (r485 m) h14 h55)
    (fun h56 => ctx.cL324 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) h43 h56)
    (fun h57 => ctx.cL18 (r1103 m) h51 h57 h101)
    (fun h58 => ctx.cL1 (r1331 m) h40 h58)
    (fun h59 => ctx.cL759 (r725 m) (Seeds.swap_first h0) h21 h14 h40 (Seeds.swap_last (Seeds.swap_first h59)) h69)

theorem t9424 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h43 : W43 m) (h51 : W51 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch15 m
    (fun h90 => t9423 ctx m h0 h14 h21 h27 h31 h40 h43 h51 h69 h90 h101)
    (fun h91 => ctx.cL1 (r509 m) (Seeds.swap_last h14) h91)
    (fun h92 => ctx.cL760 (r725 m) (Seeds.swap_first h0) h21 h14 h40 h126 h69 h92)
    (fun h93 => ctx.cL1 (r1937 m) h82 h93)
    (fun h94 => ctx.cL761 (r27 m) (Seeds.swap_last h0) h31 h40 h14 h21 (Seeds.swap_first h69) h94)
    (fun h95 => ctx.cL762 (r2896 m) (Seeds.swap_first h43) (Seeds.swap_first h51) (Seeds.swap_last h7) (Seeds.swap_last (Seeds.swap_first h139)) h21 h95)

theorem t9425 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h43 : W43 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL758 (r1 m) h0 h7 h20 h27 h40 h65 h124)
    (fun h21 => t9424 ctx m h0 h7 h14 h21 h27 h31 h40 h43 h51 h69 h82 h101 h126 h139)
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL763 (r1328 m) h40 (Seeds.swap_last h51) (Seeds.swap_last (Seeds.swap_first h23)) h27 h7 h65)

theorem t9426 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h43 : W43 m) (h51 : W51 m) (h82 : W82 m) (h101 : W101 m) (h139 : W139 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r437 m) (Seeds.swap_last h43) h114)
    (fun h115 => ctx.cL499 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) h41 h43 h51 h115)
    (fun h116 => ctx.cL764 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h82 h51 h116)
    (fun h117 => ctx.cL1 (r3377 m) h101 h117)
    (fun h118 => ctx.cL765 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h139 h43 h118)
    (fun h119 => ctx.cL573 (r1177 m) (Seeds.swap_last h51) (Seeds.swap_last h21) (Seeds.swap_last (Seeds.swap_first h119)) (Seeds.swap_last h82))

theorem t9427 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h43 : W43 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h139 : W139 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL727 (r1 m) h0 h7 h20 h27 h41 h65 h124)
    (fun h21 => t9426 ctx m h7 h14 h21 h27 h31 h41 h43 h51 h82 h101 h139)
    (fun h22 => ctx.cL766 (r1 m) h0 h7 h22 h41 h51 h65 h124)
    (fun h23 => ctx.cL18 (r4561 m) (Seeds.swap_first h23) (Seeds.swap_first h41) h69)

theorem t9428 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h51 : W51 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t9422 ctx m h0 h7 h27 h38 h51 h65 h69 h82 h101 h124 h184)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9425 ctx m h0 h7 h14 h27 h31 h40 h43 h51 h65 h69 h82 h101 h124 h126 h139)
    (fun h41 => t9427 ctx m h0 h7 h14 h27 h31 h41 h43 h51 h65 h69 h82 h101 h124 h139)

theorem t9429 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h38 : W38 m) (h52 : W52 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) : False :=
  branch12 m
    (fun h72 => ctx.cL767 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h52 h65 h72)
    (fun h73 => ctx.cL721 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h7 h65 h73)
    (fun h74 => ctx.cL1 (r649 m) (Seeds.swap_last h38) (Seeds.swap_last h74))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL768 (r1 m) h0 h7 h38 h52 h76 h124)
    (fun h77 => ctx.cL18 (r970 m) h27 h52 h77)

theorem t9430 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h27 : W27 m) (h31 : W31 m) (h52 : W52 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t9429 ctx m h0 h7 h27 h38 h52 h65 h69 h124)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => ctx.cL1 (r1329 m) h40 h52)
    (fun h41 => ctx.cL0 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_last h41) h52)

theorem t9431 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h139 : W139 m) (h184 : W184 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => ctx.cL1 (r377 m) h43 h49)
    (fun h50 => t9420 ctx m h0 h7 h14 h27 h31 h43 h50 h101 h124)
    (fun h51 => t9428 ctx m h0 h7 h14 h27 h31 h43 h51 h65 h69 h82 h101 h124 h126 h139 h184)
    (fun h52 => t9430 ctx m h0 h7 h27 h31 h52 h65 h69 h124)
    (fun h53 => ctx.cL68 (r3627 m) (Seeds.swap_last (Seeds.swap_first h14)) (Seeds.swap_first h82) (Seeds.swap_last h43) (Seeds.swap_last h139) h7 h53)

theorem t9432 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h126 : W126 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r921 m) (Seeds.swap_last h126) (Seeds.swap_last h138))
    (fun h139 => t9431 ctx m h0 h7 h14 h27 h31 h43 h65 h69 h82 h101 h124 h126 h139 h184)
    (fun h140 => ctx.cL329 (r921 m) (Seeds.swap_last h126) h140 h124 (Seeds.swap_first h184))
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL0 (r129 m) h7 (Seeds.swap_last h14) h142)
    (fun h143 => ctx.cL20 (r129 m) h7 (Seeds.swap_last h14) (Seeds.swap_last h143))

theorem t9433 (ctx : Inputs G) (m : Model G) (h14 : W14 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h88 : W88 m) (h101 : W101 m) (h184 : W184 m) : False :=
  branch15 m
    (fun h90 => ctx.cL771 (r2475 m) (Seeds.swap_last (Seeds.swap_first h69)) h184 (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_first h90) h88)
    (fun h91 => ctx.cL1 (r509 m) (Seeds.swap_last h14) h91)
    (fun h92 => ctx.cL772 (r4155 m) (Seeds.swap_last (Seeds.swap_first h101)) (Seeds.swap_last (Seeds.swap_first h184)) (Seeds.swap_last (Seeds.swap_first h82)) (Seeds.swap_last (Seeds.swap_first h69)) (Seeds.swap_last h92) (Seeds.swap_last h88))
    (fun h93 => ctx.cL1 (r1937 m) h82 h93)
    (fun h94 => ctx.cL1 (r2057 m) h88 h94)
    (fun h95 => ctx.cL0 (r3857 m) (Seeds.swap_first h82) (Seeds.swap_last h95) h88)

theorem t9434 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h21 : W21 m) (h27 : W27 m) (h38 : W38 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch14 m
    (fun h84 => ctx.cL1 (r173 m) (Seeds.swap_last h7) h84)
    (fun h85 => ctx.cL769 (r1 m) h0 h7 h21 h27 h38 h65 h85)
    (fun h86 => ctx.cL753 (r2475 m) (Seeds.swap_last (Seeds.swap_first h69)) h184 (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h101)) h86)
    (fun h87 => ctx.cL770 (r1450 m) (Seeds.swap_first h7) (Seeds.swap_first h21) h0 h87 (Seeds.swap_last (Seeds.swap_first h65)) h27 h38)
    (fun h88 => t9433 ctx m h14 h65 h69 h82 h88 h101 h184)
    (fun h89 => ctx.cL773 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h38 h21 h124 h89)

theorem t9435 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h127 : W127 m) (h184 : W184 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL1 (r601 m) h20 h38)
    (fun h21 => t9434 ctx m h0 h7 h14 h21 h27 h38 h65 h69 h82 h101 h124 h184)
    (fun h22 => ctx.cL51 (r27 m) (Seeds.swap_last h0) h31 h38 h14 h22 (Seeds.swap_first h69) h127)
    (fun h23 => ctx.cL50 (r27 m) (Seeds.swap_last h0) h31 h38 h14 h23 (Seeds.swap_first h69) h127)

theorem t9436 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h43 : W43 m) (h69 : W69 m) (h101 : W101 m) (h110 : W110 m) (h127 : W127 m) (h166 : W166 m) : False :=
  branch9 m
    (fun h54 => ctx.cL776 (r90 m) h54 h14 h31 h40 h0 (Seeds.swap_last h110) h69 (Seeds.swap_last h127))
    (fun h55 => ctx.cL542 (r579 m) (Seeds.swap_last h55) (Seeds.swap_last h110) (Seeds.swap_last h31) (Seeds.swap_last h43) (Seeds.swap_first h101) h27)
    (fun h56 => ctx.cL324 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) h43 h56)
    (fun h57 => ctx.cL777 (r4491 m) (Seeds.swap_last (Seeds.swap_first h40)) (Seeds.swap_first h166) (Seeds.swap_last h57) (Seeds.swap_first h31) h43 (Seeds.swap_last h101))
    (fun h58 => ctx.cL1 (r1331 m) h40 h58)
    (fun h59 => ctx.cL759 (r725 m) (Seeds.swap_first h0) h21 h14 h40 (Seeds.swap_last (Seeds.swap_first h59)) h69)

theorem t9437 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h43 : W43 m) (h69 : W69 m) (h101 : W101 m) (h127 : W127 m) (h166 : W166 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r317 m) (Seeds.swap_last h31) h108)
    (fun h109 => ctx.cL775 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) h166 h109 h43)
    (fun h110 => t9436 ctx m h0 h14 h21 h27 h31 h40 h43 h69 h101 h110 h127 h166)
    (fun h111 => ctx.cL778 (r2955 m) (Seeds.swap_last (Seeds.swap_first h43)) h101 (Seeds.swap_last h27) (Seeds.swap_last h166) (Seeds.swap_first h111) h40)
    (fun h112 => ctx.cL779 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) (Seeds.swap_last h101) h112 h43)
    (fun h113 => ctx.cL360 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) (Seeds.swap_last h113) h43)

theorem t9438 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h101 : W101 m) (h124 : W124 m) (h127 : W127 m) (h166 : W166 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL758 (r1 m) h0 h7 h20 h27 h40 h65 h124)
    (fun h21 => t9437 ctx m h0 h14 h21 h27 h31 h40 h43 h69 h101 h127 h166)
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL727 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 (Seeds.swap_last h23) h124 h65)

theorem t9439 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h101 : W101 m) (h124 : W124 m) (h127 : W127 m) (h159 : W159 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1013 m) (Seeds.swap_last h27) h162)
    (fun h163 => ctx.cL774 (r3175 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h163) (Seeds.swap_first h0) (Seeds.swap_last h40))
    (fun h164 => ctx.cL1 (r1371 m) (Seeds.swap_last h40) h164)
    (fun h165 => ctx.cL1 (r2561 m) h159 h165)
    (fun h166 => t9438 ctx m h0 h7 h14 h27 h31 h40 h43 h65 h69 h101 h124 h127 h166)
    (fun h167 => ctx.cL780 (r3175 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h167) (Seeds.swap_first h0) (Seeds.swap_last h40))

theorem t9440 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h41 : W41 m) (h69 : W69 m) (h73 : W73 m) (h127 : W127 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL507 (r5 m) h0 h20 h14 h41 h69 h127)
    (fun h21 => ctx.cL782 (r725 m) (Seeds.swap_first h0) h21 h14 (Seeds.swap_last h41) h31 h127 h73)
    (fun h22 => ctx.cL783 (r253 m) h31 (Seeds.swap_last h0) h41 h73 h14 h22 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h23 => ctx.cL18 (r4561 m) (Seeds.swap_first h23) (Seeds.swap_first h41) h69)

theorem t9441 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h65 : W65 m) (h69 : W69 m) (h124 : W124 m) (h127 : W127 m) : False :=
  branch12 m
    (fun h72 => ctx.cL781 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h65 h72)
    (fun h73 => t9440 ctx m h0 h7 h14 h31 h41 h69 h73 h127)
    (fun h74 => ctx.cL784 (r253 m) h31 (Seeds.swap_last h0) h41 (Seeds.swap_first h69) (Seeds.swap_last h74) h14 (Seeds.swap_last (Seeds.swap_first h127)))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL785 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h7 h65 (Seeds.swap_last h76))
    (fun h77 => ctx.cL1 (r2761 m) h41 h77)

theorem t9442 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h127 : W127 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t9435 ctx m h0 h7 h14 h27 h31 h38 h65 h69 h82 h101 h124 h127 h184)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9439 ctx m h0 h7 h14 h27 h31 h40 h43 h65 h69 h101 h124 h127 h159)
    (fun h41 => t9441 ctx m h0 h7 h14 h27 h31 h41 h65 h69 h124 h127)

theorem t9443 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h159 : W159 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => t9432 ctx m h0 h7 h14 h27 h31 h43 h65 h69 h82 h101 h124 h126 h184)
    (fun h127 => t9442 ctx m h0 h7 h14 h27 h31 h43 h65 h69 h82 h101 h124 h127 h159 h184)
    (fun h128 => ctx.cL0 (r3 m) h0 h14 h128)
    (fun h129 => ctx.cL0 (r1719 m) h129 (Seeds.swap_last h124) h159)
    (fun h130 => ctx.cL20 (r3279 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h131 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)

theorem t9444 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h101 : W101 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL1 (r1011 m) (Seeds.swap_last h27) h156)
    (fun h157 => ctx.cL20 (r3085 m) (Seeds.swap_last (Seeds.swap_first h157)) (Seeds.swap_first h43) (Seeds.swap_first h31))
    (fun h158 => ctx.cL329 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) h158 h43)
    (fun h159 => t9443 ctx m h0 h7 h14 h27 h31 h43 h65 h69 h82 h101 h124 h159 h184)
    (fun h160 => ctx.cL1 (r2721 m) (Seeds.swap_last h160) (Seeds.swap_last h184))
    (fun h161 => ctx.cL20 (r3397 m) h161 (Seeds.swap_last (Seeds.swap_first h43)) (Seeds.swap_last (Seeds.swap_first h31)))

theorem t9445 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h43 : W43 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => ctx.cL1 (r435 m) (Seeds.swap_last h43) (Seeds.swap_last h97))
    (fun h98 => ctx.cL749 m h0 h7 h14 h27 h31 h43 h65 h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r2529 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => t9444 ctx m h0 h7 h14 h27 h31 h43 h65 h69 h82 h101 h124 h184)

theorem t9446 (ctx : Inputs G) (m : Model G) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h45 : W45 m) (h53 : W53 m) (h97 : W97 m) (h161 : W161 m) : False :=
  branch9 m
    (fun h54 => ctx.cL789 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) (Seeds.swap_last h38) (Seeds.swap_last (Seeds.swap_first h161)) h45 h54)
    (fun h55 => ctx.cL1 (r485 m) h14 h55)
    (fun h56 => ctx.cL1 (r611 m) h38 h56)
    (fun h57 => ctx.cL790 (r3017 m) (Seeds.swap_first h45) (Seeds.swap_last h53) (Seeds.swap_last h27) (Seeds.swap_last (Seeds.swap_first h97)) h57 h38)
    (fun h58 => ctx.cL0 (r3017 m) (Seeds.swap_first h45) (Seeds.swap_last h53) h58)
    (fun h59 => ctx.cL20 (r3017 m) (Seeds.swap_first h45) (Seeds.swap_last h53) (Seeds.swap_last h59))

theorem t9447 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h38 : W38 m) (h45 : W45 m) (h65 : W65 m) (h97 : W97 m) (h124 : W124 m) (h161 : W161 m) : False :=
  branch8 m
    (fun h48 => ctx.cL25 (r3289 m) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h27)) (Seeds.swap_last (Seeds.swap_first h7)) h48)
    (fun h49 => ctx.cL788 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) (Seeds.swap_last h38) h97 (Seeds.swap_last (Seeds.swap_first h161)) h45 h49)
    (fun h50 => ctx.cL1 (r609 m) h38 h50)
    (fun h51 => ctx.cL1 (r1097 m) h45 h51)
    (fun h52 => ctx.cL199 (r2175 m) (Seeds.swap_first h31) (Seeds.swap_first h27) (Seeds.swap_last h38) h97 (Seeds.swap_last (Seeds.swap_first h161)) h45 h52)
    (fun h53 => t9446 ctx m h14 h27 h31 h38 h45 h53 h97 h161)

theorem t9448 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h14 : W14 m) (h21 : W21 m) (h31 : W31 m) (h40 : W40 m) (h54 : W54 m) (h69 : W69 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch22 m
    (fun h132 => ctx.cL1 (r937 m) (Seeds.swap_last h21) (Seeds.swap_last h132))
    (fun h133 => ctx.cL791 (r90 m) h54 h14 h31 h21 h0 h69 (Seeds.swap_last h133))
    (fun h134 => ctx.cL1 (r1369 m) (Seeds.swap_last h40) (Seeds.swap_last h134))
    (fun h135 => ctx.cL792 (r90 m) h54 h14 h31 h40 h0 (Seeds.swap_first h130) h135)
    (fun h136 => ctx.cL28 (r1647 m) (Seeds.swap_last (Seeds.swap_first h138)) h130 h124 h136 (Seeds.swap_first h184))
    (fun h137 => ctx.cL793 (r725 m) (Seeds.swap_first h0) h21 h14 h40 h31 h137 h130)

theorem t9449 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h21 : W21 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h45 : W45 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch9 m
    (fun h54 => t9448 ctx m h0 h14 h21 h31 h40 h54 h69 h124 h130 h138 h184)
    (fun h55 => ctx.cL781 (r2289 m) (Seeds.swap_first h27) (Seeds.swap_first h31) (Seeds.swap_last h40) (Seeds.swap_last h161) h45 h55)
    (fun h56 => ctx.cL794 (r1451 m) (Seeds.swap_first h7) (Seeds.swap_first h21) (Seeds.swap_last h14) h82 (Seeds.swap_first h138) h45 h56)
    (fun h57 => ctx.cL18 (r863 m) h21 h57 h82)
    (fun h58 => ctx.cL1 (r1331 m) h40 h58)
    (fun h59 => ctx.cL759 (r725 m) (Seeds.swap_first h0) h21 h14 h40 (Seeds.swap_last (Seeds.swap_first h59)) h69)

theorem t9450 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h40 : W40 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL758 (r1 m) h0 h7 h20 h27 h40 h65 h124)
    (fun h21 => t9449 ctx m h0 h7 h14 h21 h27 h31 h40 h45 h69 h82 h124 h130 h138 h161 h184)
    (fun h22 => ctx.cL1 (r1321 m) h22 h40)
    (fun h23 => ctx.cL727 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h40 h7 (Seeds.swap_last h23) h124 h65)

theorem t9451 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h41 : W41 m) (h69 : W69 m) (h73 : W73 m) (h95 : W95 m) (h130 : W130 m) : False :=
  branch3 m
    (fun h18 => ctx.cL1 (r5 m) h0 h18)
    (fun h19 => ctx.cL1 (r131 m) h7 h19)
    (fun h20 => ctx.cL0 (r3629 m) (Seeds.swap_last (Seeds.swap_first h14)) h95 (Seeds.swap_last h20))
    (fun h21 => ctx.cL797 (r27 m) (Seeds.swap_last h0) h31 h21 h73 h95 h130)
    (fun h22 => ctx.cL20 (r3629 m) (Seeds.swap_last (Seeds.swap_first h14)) h95 h22)
    (fun h23 => ctx.cL18 (r4561 m) (Seeds.swap_first h23) (Seeds.swap_first h41) h69)

theorem t9452 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h31 : W31 m) (h41 : W41 m) (h65 : W65 m) (h69 : W69 m) (h73 : W73 m) (h82 : W82 m) (h97 : W97 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch15 m
    (fun h90 => ctx.cL280 (r1535 m) (Seeds.swap_first h90) h82 h73 (Seeds.swap_first h184))
    (fun h91 => ctx.cL18 (r287 m) h73 h91 h184)
    (fun h92 => ctx.cL795 (r253 m) h31 (Seeds.swap_last h0) h41 (Seeds.swap_first h69) h14 (Seeds.swap_last h92) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h93 => ctx.cL1 (r1937 m) h82 h93)
    (fun h94 => ctx.cL796 (r2417 m) (Seeds.swap_first h69) (Seeds.swap_first h73) (Seeds.swap_last h65) h184 h97 h94 h82)
    (fun h95 => t9451 ctx m h0 h7 h14 h31 h41 h69 h73 h95 h130)

theorem t9453 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h41 : W41 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch12 m
    (fun h72 => ctx.cL781 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h65 h72)
    (fun h73 => t9452 ctx m h0 h7 h14 h31 h41 h65 h69 h73 h82 h97 h130 h184)
    (fun h74 => ctx.cL798 (r3175 m) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_first h0) h74 (Seeds.swap_last h41))
    (fun h75 => ctx.cL1 (r1697 m) h69 h75)
    (fun h76 => ctx.cL785 (r967 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h41) (Seeds.swap_first h124) h7 h65 (Seeds.swap_last h76))
    (fun h77 => ctx.cL1 (r2761 m) h41 h77)

theorem t9454 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h161 : W161 m) (h184 : W184 m) : False :=
  branch6 m
    (fun h36 => ctx.cL1 (r29 m) (Seeds.swap_last h0) h36)
    (fun h37 => ctx.cL1 (r257 m) h31 h37)
    (fun h38 => t9447 ctx m h7 h14 h27 h31 h38 h45 h65 h97 h124 h161)
    (fun h39 => ctx.cL1 (r971 m) h27 h39)
    (fun h40 => t9450 ctx m h0 h7 h14 h27 h31 h40 h45 h65 h69 h82 h124 h130 h138 h161 h184)
    (fun h41 => t9453 ctx m h0 h7 h14 h27 h31 h41 h65 h69 h82 h97 h124 h130 h184)

theorem t9455 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h130 : W130 m) (h138 : W138 m) (h184 : W184 m) : False :=
  branch26 m
    (fun h156 => ctx.cL329 (r4023 m) (Seeds.swap_first h184) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h156)) (Seeds.swap_last h124))
    (fun h157 => ctx.cL20 (r3063 m) (Seeds.swap_first h157) (Seeds.swap_first h124) (Seeds.swap_first h130))
    (fun h158 => ctx.cL20 (r3783 m) (Seeds.swap_first h158) (Seeds.swap_first h130) (Seeds.swap_first h124))
    (fun h159 => ctx.cL20 (r3279 m) (Seeds.swap_first h159) (Seeds.swap_last (Seeds.swap_first h124)) (Seeds.swap_last (Seeds.swap_first h130)))
    (fun h160 => ctx.cL20 (r3999 m) (Seeds.swap_first h160) (Seeds.swap_last (Seeds.swap_first h130)) (Seeds.swap_last (Seeds.swap_first h124)))
    (fun h161 => t9454 ctx m h0 h7 h14 h27 h31 h45 h65 h69 h82 h97 h124 h130 h138 h161 h184)

theorem t9456 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h130 : W130 m) (h184 : W184 m) : False :=
  branch23 m
    (fun h138 => t9455 ctx m h0 h7 h14 h27 h31 h45 h65 h69 h82 h97 h124 h130 h138 h184)
    (fun h139 => ctx.cL1 (r1153 m) (Seeds.swap_last h45) (Seeds.swap_last h139))
    (fun h140 => ctx.cL799 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h45 h31 h140)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL1 (r1953 m) h130 h142)
    (fun h143 => ctx.cL0 (r3153 m) (Seeds.swap_first h124) (Seeds.swap_last h143) h130)

theorem t9457 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h97 : W97 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch21 m
    (fun h126 => ctx.cL786 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h14 h45 h126 h65)
    (fun h127 => ctx.cL787 m h0 h7 h14 h27 h45 h65 h127)
    (fun h128 => ctx.cL0 (r3 m) h0 h14 h128)
    (fun h129 => ctx.cL20 (r481 m) h14 (Seeds.swap_last h31) (Seeds.swap_last h129))
    (fun h130 => t9456 ctx m h0 h7 h14 h27 h31 h45 h65 h69 h82 h97 h124 h130 h184)
    (fun h131 => ctx.cL1 (r2697 m) (Seeds.swap_last h131) h184)

theorem t9458 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h45 : W45 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch16 m
    (fun h96 => ctx.cL1 (r315 m) (Seeds.swap_last h31) (Seeds.swap_last h96))
    (fun h97 => t9457 ctx m h0 h7 h14 h27 h31 h45 h65 h69 h82 h97 h124 h184)
    (fun h98 => ctx.cL800 m h0 h7 h14 h27 h45 h65 h98)
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL20 (r2529 m) h65 (Seeds.swap_last h100) (Seeds.swap_last h82))
    (fun h101 => ctx.cL801 m h0 h7 h14 h27 h31 h45 h101)

theorem t9459 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) (h184 : W184 m) : False :=
  branch7 m
    (fun h42 => ctx.cL716 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h31 h7 (Seeds.swap_first h42) h65)
    (fun h43 => t9445 ctx m h0 h7 h14 h27 h31 h43 h65 h69 h82 h124 h184)
    (fun h44 => ctx.cL1 (r483 m) h14 h44)
    (fun h45 => t9458 ctx m h0 h7 h14 h27 h31 h45 h65 h69 h82 h124 h184)
    (fun h46 => ctx.cL20 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) h82 h46)
    (fun h47 => ctx.cL802 (r744 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h14 (Seeds.swap_last h47) h65 (Seeds.swap_first h69))

theorem t9460 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h69 : W69 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch30 m
    (fun h180 => ctx.cL1 (r1755 m) (Seeds.swap_last h69) (Seeds.swap_last h180))
    (fun h181 => ctx.cL1 (r1857 m) (Seeds.swap_last h124) h181)
    (fun h182 => ctx.cL1 (r1995 m) (Seeds.swap_last h82) (Seeds.swap_last h182))
    (fun h183 => ctx.cL1 (r2571 m) (Seeds.swap_last h65) h183)
    (fun h184 => t9459 ctx m h0 h7 h14 h27 h31 h65 h69 h82 h124 h184)
    (fun h185 => ctx.cL803 m h0 h7 h14 h27 h69 h185)

theorem t9461 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h82 : W82 m) (h124 : W124 m) : False :=
  branch11 m
    (fun h66 => ctx.cL748 m h0 h7 h14 h27 h66 h82)
    (fun h67 => ctx.cL1 (r313 m) (Seeds.swap_last h31) (Seeds.swap_last h67))
    (fun h68 => ctx.cL1 (r505 m) (Seeds.swap_last h14) h68)
    (fun h69 => t9460 ctx m h0 h7 h14 h27 h31 h65 h69 h82 h124)
    (fun h70 => ctx.cL1 (r1929 m) h70 h82)
    (fun h71 => ctx.cL20 (r3855 m) (Seeds.swap_first h82) (Seeds.swap_last (Seeds.swap_first h71)) (Seeds.swap_last (Seeds.swap_first h65)))

theorem t9462 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h31 : W31 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL715 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h79 h31)
    (fun h80 => ctx.cL1 (r507 m) (Seeds.swap_last h14) h80)
    (fun h81 => t9418 ctx m h0 h7 h14 h27 h31 h65 h81 h124)
    (fun h82 => t9461 ctx m h0 h7 h14 h27 h31 h65 h82 h124)
    (fun h83 => ctx.cL804 (r126 m) h7 h0 (Seeds.swap_last h14) (Seeds.swap_first h65) h83 h31)

theorem t9463 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h14 : W14 m) (h27 : W27 m) (h65 : W65 m) (h124 : W124 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => t9462 ctx m h0 h7 h14 h27 h31 h65 h124)
    (fun h32 => ctx.cL1 (r481 m) h14 h32)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL758 m h0 h7 h14 h27 h34 h65 h124)
    (fun h35 => ctx.cL727 m h0 h7 h14 h27 h35 h65 h124)

theorem t9464 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h72 : W72 m) (h133 : W133 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r27 m) (Seeds.swap_last h0) h30)
    (fun h31 => ctx.cL1 (r257 m) h31 h37)
    (fun h32 => ctx.cL805 (r723 m) (Seeds.swap_first h0) h15 h20 h32 h133 h72)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => ctx.cL726 (r625 m) (Seeds.swap_last h20) (Seeds.swap_last h72) (Seeds.swap_last h37) (Seeds.swap_first h15) h34 (Seeds.swap_last h133))
    (fun h35 => ctx.cL408 (r223 m) (Seeds.swap_last h72) (Seeds.swap_last h20) (Seeds.swap_first h15) h35 (Seeds.swap_first h133))

theorem t9465 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h76 : W76 m) (h87 : W87 m) (h114 : W114 m) (h133 : W133 m) (h146 : W146 m) : False :=
  branch9 m
    (fun h54 => ctx.cL806 (r2995 m) (Seeds.swap_last (Seeds.swap_first h114)) h53 (Seeds.swap_last h27) (Seeds.swap_last h54) (Seeds.swap_last h37))
    (fun h55 => ctx.cL807 (r723 m) (Seeds.swap_first h0) h15 h20 h37 h55 h133 h76)
    (fun h56 => ctx.cL1 (r605 m) h20 h56)
    (fun h57 => ctx.cL808 (r4519 m) (Seeds.swap_last (Seeds.swap_first h146)) (Seeds.swap_last (Seeds.swap_first h53)) (Seeds.swap_first h20) (Seeds.swap_last h57) (Seeds.swap_last (Seeds.swap_first h114)) h15)
    (fun h58 => ctx.cL18 (r856 m) h15 h58 h76)
    (fun h59 => ctx.cL809 (r3484 m) h53 (Seeds.swap_last (Seeds.swap_first h114)) (Seeds.swap_last (Seeds.swap_first h87)) (Seeds.swap_first h59) (Seeds.swap_first h20) h15)

theorem t9466 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h27 : W27 m) (h65 : W65 m) (h76 : W76 m) (h83 : W83 m) (h87 : W87 m) (h104 : W104 m) (h119 : W119 m) (h124 : W124 m) (h186 : W186 m) : False :=
  branch16 m
    (fun h96 => ctx.cL813 (r2223 m) (Seeds.swap_first h96) h65 h104 (Seeds.swap_last h76) (Seeds.swap_first h186) h83 (Seeds.swap_first h87))
    (fun h97 => ctx.cL814 m h0 h7 h15 h27 h83 h97 h124)
    (fun h98 => ctx.cL0 (r3689 m) (Seeds.swap_last (Seeds.swap_first h98)) h119 (Seeds.swap_last h104))
    (fun h99 => ctx.cL1 (r2529 m) h65 h99)
    (fun h100 => ctx.cL0 (r2529 m) h65 (Seeds.swap_last h100) h83)
    (fun h101 => ctx.cL1 (r3369 m) h83 h101)

theorem t9467 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h53 : W53 m) (h65 : W65 m) (h76 : W76 m) (h87 : W87 m) (h104 : W104 m) (h119 : W119 m) (h124 : W124 m) (h186 : W186 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r171 m) (Seeds.swap_last h7) h78)
    (fun h79 => ctx.cL811 (r2467 m) (Seeds.swap_first h186) (Seeds.swap_last h65) (Seeds.swap_last h76) (Seeds.swap_first h104) (Seeds.swap_first h79) (Seeds.swap_last (Seeds.swap_first h119)))
    (fun h80 => ctx.cL812 (r4804 m) (Seeds.swap_first h53) (Seeds.swap_last (Seeds.swap_first h119)) (Seeds.swap_last (Seeds.swap_first h87)) (Seeds.swap_first h20) (Seeds.swap_last h80) h15)
    (fun h81 => ctx.cL1 (r1817 m) h81 h87)
    (fun h82 => ctx.cL18 (r3857 m) (Seeds.swap_first h82) h119 h76)
    (fun h83 => t9466 ctx m h0 h7 h15 h27 h65 h76 h83 h87 h104 h119 h124 h186)

theorem t9468 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h76 : W76 m) (h87 : W87 m) (h104 : W104 m) (h124 : W124 m) (h133 : W133 m) (h146 : W146 m) (h186 : W186 m) : False :=
  branch19 m
    (fun h114 => t9465 ctx m h0 h15 h20 h27 h37 h53 h76 h87 h114 h133 h146)
    (fun h115 => ctx.cL753 (r2091 m) (Seeds.swap_last h76) (Seeds.swap_last h186) (Seeds.swap_last h87) (Seeds.swap_last h65) (Seeds.swap_last h115))
    (fun h116 => ctx.cL1 (r689 m) (Seeds.swap_last h104) h116)
    (fun h117 => ctx.cL810 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h146 h53 h117)
    (fun h118 => ctx.cL1 (r3485 m) h53 h118)
    (fun h119 => t9467 ctx m h0 h7 h15 h20 h27 h53 h65 h76 h87 h104 h119 h124 h186)

theorem t9469 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h76 : W76 m) (h87 : W87 m) (h104 : W104 m) (h124 : W124 m) (h133 : W133 m) (h146 : W146 m) : False :=
  branch31 m
    (fun h186 => t9468 ctx m h0 h7 h15 h20 h27 h37 h53 h65 h76 h87 h104 h124 h133 h146 h186)
    (fun h187 => ctx.cL1 (r1859 m) (Seeds.swap_last h124) h187)
    (fun h188 => ctx.cL1 (r2091 m) (Seeds.swap_last h76) h188)
    (fun h189 => ctx.cL20 (r1359 m) h146 (Seeds.swap_last h133) (Seeds.swap_last (Seeds.swap_first h189)))
    (fun h190 => ctx.cL0 (r1359 m) h146 (Seeds.swap_last h133) (Seeds.swap_first h190))
    (fun h191 => ctx.cL243 (r1 m) h0 h7 h27 h76 h191)

theorem t9470 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h76 : W76 m) (h87 : W87 m) (h104 : W104 m) (h124 : W124 m) (h133 : W133 m) (h163 : W163 m) : False :=
  branch24 m
    (fun h144 => ctx.cL734 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 h144 h76)
    (fun h145 => ctx.cL1 (r1185 m) (Seeds.swap_last h145) (Seeds.swap_last h163))
    (fun h146 => t9469 ctx m h0 h7 h15 h20 h27 h37 h53 h65 h76 h87 h104 h124 h133 h146)
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL0 (r131 m) h7 (Seeds.swap_last h20) h148)
    (fun h149 => ctx.cL20 (r131 m) h7 (Seeds.swap_last h20) (Seeds.swap_last h149))

theorem t9471 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h87 : W87 m) (h104 : W104 m) (h124 : W124 m) (h133 : W133 m) (h163 : W163 m) : False :=
  branch12 m
    (fun h72 => t9464 ctx m h0 h15 h20 h27 h37 h72 h133)
    (fun h73 => ctx.cL1 (r337 m) (Seeds.swap_last h37) (Seeds.swap_last h73))
    (fun h74 => ctx.cL1 (r657 m) (Seeds.swap_last h74) h104)
    (fun h75 => ctx.cL0 (r2421 m) (Seeds.swap_first h75) (Seeds.swap_last h65) h87)
    (fun h76 => t9470 ctx m h0 h7 h15 h20 h27 h37 h53 h65 h76 h87 h104 h124 h133 h163)
    (fun h77 => ctx.cL20 (r3141 m) (Seeds.swap_first h87) (Seeds.swap_last (Seeds.swap_first h65)) (Seeds.swap_last (Seeds.swap_first h77)))

theorem t9472 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h87 : W87 m) (h104 : W104 m) (h124 : W124 m) (h133 : W133 m) : False :=
  branch27 m
    (fun h162 => ctx.cL1 (r1065 m) (Seeds.swap_last h133) (Seeds.swap_last h162))
    (fun h163 => t9471 ctx m h0 h7 h15 h20 h27 h37 h53 h65 h87 h104 h124 h133 h163)
    (fun h164 => ctx.cL20 (r1013 m) (Seeds.swap_last h27) h164 h104)
    (fun h165 => ctx.cL20 (r3507 m) (Seeds.swap_last h53) (Seeds.swap_last (Seeds.swap_first h165)) (Seeds.swap_last h37))
    (fun h166 => ctx.cL746 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_first h37) h166 h104 (Seeds.swap_last h53))
    (fun h167 => ctx.cL1 (r3507 m) (Seeds.swap_last h53) h167)

theorem t9473 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h87 : W87 m) (h104 : W104 m) (h124 : W124 m) : False :=
  branch22 m
    (fun h132 => ctx.cL719 (r1 m) h0 h7 h20 h27 h53 h132)
    (fun h133 => t9472 ctx m h0 h7 h15 h20 h27 h37 h53 h65 h87 h104 h124 h133)
    (fun h134 => ctx.cL0 (r5 m) h0 h20 h134)
    (fun h135 => ctx.cL20 (r601 m) h20 (Seeds.swap_last h37) (Seeds.swap_last h135))
    (fun h136 => ctx.cL747 (r1 m) h0 h7 h27 h53 h65 h136)
    (fun h137 => ctx.cL20 (r5 m) h0 h20 h137)

theorem t9474 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h53 : W53 m) (h65 : W65 m) (h87 : W87 m) (h124 : W124 m) : False :=
  branch17 m
    (fun h102 => ctx.cL1 (r339 m) (Seeds.swap_last h37) (Seeds.swap_last h102))
    (fun h103 => ctx.cL718 (r1 m) h0 h7 h20 h27 h53 h103)
    (fun h104 => t9473 ctx m h0 h7 h15 h20 h27 h37 h53 h65 h87 h104 h124)
    (fun h105 => ctx.cL1 (r2531 m) h65 h105)
    (fun h106 => ctx.cL20 (r4803 m) (Seeds.swap_first h53) (Seeds.swap_last (Seeds.swap_first h106)) (Seeds.swap_last h27))
    (fun h107 => ctx.cL1 (r3483 m) h53 h107)

theorem t9475 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h65 : W65 m) (h87 : W87 m) (h124 : W124 m) : False :=
  branch8 m
    (fun h48 => ctx.cL716 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 (Seeds.swap_first h48) h65)
    (fun h49 => ctx.cL717 (r745 m) (Seeds.swap_last (Seeds.swap_first h0)) h27 h37 h7 h49 h87)
    (fun h50 => ctx.cL1 (r603 m) h20 h50)
    (fun h51 => ctx.cL18 (r3019 m) (Seeds.swap_first h51) (Seeds.swap_first h87) h15)
    (fun h52 => ctx.cL488 (r1 m) h0 h7 h20 h27 h52 h65)
    (fun h53 => t9474 ctx m h0 h7 h15 h20 h27 h37 h53 h65 h87 h124)

theorem t9476 (ctx : Inputs G) (m : Model G) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h49 : W49 m) (h88 : W88 m) (h115 : W115 m) (h124 : W124 m) (h145 : W145 m) : False :=
  branch23 m
    (fun h138 => ctx.cL1 (r915 m) (Seeds.swap_last h15) (Seeds.swap_last h138))
    (fun h139 => ctx.cL1 (r1121 m) h139 h145)
    (fun h140 => ctx.cL393 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h88 h140 h145 h49)
    (fun h141 => ctx.cL1 (r1833 m) h124 h141)
    (fun h142 => ctx.cL18 (r1491 m) (Seeds.swap_last (Seeds.swap_first h7)) (Seeds.swap_last h142) h115)
    (fun h143 => ctx.cL815 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h88 (Seeds.swap_last h143) h49 h115)

theorem t9477 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h15 : W15 m) (h20 : W20 m) (h37 : W37 m) (h75 : W75 m) (h124 : W124 m) (h132 : W132 m) (h145 : W145 m) (h165 : W165 m) (h190 : W190 m) (h203 : W203 m) : False :=
  branch28 m
    (fun h168 => ctx.cL820 (r945 m) (Seeds.swap_last h132) h145 (Seeds.swap_last h168) (Seeds.swap_first h190) (Seeds.swap_first h203))
    (fun h169 => ctx.cL821 (r2625 m) (Seeds.swap_last h165) (Seeds.swap_last h190) (Seeds.swap_last (Seeds.swap_first h124)) h169 (Seeds.swap_last (Seeds.swap_first h203)))
    (fun h170 => ctx.cL822 (r723 m) (Seeds.swap_first h0) h15 h20 h37 h132 h170 h75)
    (fun h171 => ctx.cL823 (r2847 m) (Seeds.swap_last h190) (Seeds.swap_last h165) (Seeds.swap_first h132) (Seeds.swap_last h171) (Seeds.swap_last (Seeds.swap_first h203)))
    (fun h172 => ctx.cL824 (r3045 m) (Seeds.swap_first h145) (Seeds.swap_first h124) (Seeds.swap_first h165) (Seeds.swap_last (Seeds.swap_first h203)) (Seeds.swap_last h132) (Seeds.swap_first h172))
    (fun h173 => ctx.cL825 (r2847 m) (Seeds.swap_last h190) (Seeds.swap_last h165) (Seeds.swap_first h132) (Seeds.swap_last (Seeds.swap_first h173)) (Seeds.swap_last (Seeds.swap_first h145)) (Seeds.swap_last (Seeds.swap_first h203)))

theorem t9478 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h116 : W116 m) (h124 : W124 m) (h132 : W132 m) (h145 : W145 m) (h165 : W165 m) (h190 : W190 m) : False :=
  branch33 m
    (fun h198 => ctx.cL816 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h88 h145 h198 h49 h116)
    (fun h199 => ctx.cL817 (r4817 m) (Seeds.swap_first h107) (Seeds.swap_first h116) (Seeds.swap_last (Seeds.swap_first h88)) (Seeds.swap_last (Seeds.swap_first h199)) (Seeds.swap_last (Seeds.swap_first h75)) (Seeds.swap_first h65))
    (fun h200 => ctx.cL1 (r2117 m) (Seeds.swap_last h88) h200)
    (fun h201 => ctx.cL818 (r690 m) h116 (Seeds.swap_last h49) (Seeds.swap_first h88) (Seeds.swap_last h7) h15 (Seeds.swap_last h201) (Seeds.swap_last (Seeds.swap_first h145)))
    (fun h202 => ctx.cL819 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h88 h145 h202 h49)
    (fun h203 => t9477 ctx m h0 h15 h20 h37 h75 h124 h132 h145 h165 h190 h203)

theorem t9479 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h132 : W132 m) (h145 : W145 m) (h165 : W165 m) (h190 : W190 m) : False :=
  branch19 m
    (fun h114 => ctx.cL1 (r461 m) (Seeds.swap_last h49) (Seeds.swap_last h114))
    (fun h115 => t9476 ctx m h7 h15 h20 h49 h88 h115 h124 h145)
    (fun h116 => t9478 ctx m h0 h7 h15 h20 h37 h49 h65 h75 h88 h107 h116 h124 h132 h145 h165 h190)
    (fun h117 => ctx.cL765 (r1449 m) (Seeds.swap_first h7) (Seeds.swap_first h15) (Seeds.swap_last h20) h145 h49 h117)
    (fun h118 => ctx.cL1 (r3497 m) h107 h118)
    (fun h119 => ctx.cL826 (r4347 m) (Seeds.swap_last (Seeds.swap_first h20)) (Seeds.swap_first h88) (Seeds.swap_last h49) (Seeds.swap_first h119) (Seeds.swap_last h145) (Seeds.swap_first h15))

theorem t9480 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h37 : W37 m) (h49 : W49 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h132 : W132 m) (h165 : W165 m) (h190 : W190 m) : False :=
  branch24 m
    (fun h144 => ctx.cL1 (r945 m) (Seeds.swap_last h132) (Seeds.swap_last h144))
    (fun h145 => t9479 ctx m h0 h7 h15 h20 h37 h49 h65 h75 h88 h107 h124 h132 h145 h165 h190)
    (fun h146 => ctx.cL329 (r945 m) (Seeds.swap_last h132) h146 h124 (Seeds.swap_first h190))
    (fun h147 => ctx.cL1 (r1835 m) h124 h147)
    (fun h148 => ctx.cL0 (r131 m) h7 (Seeds.swap_last h20) h148)
    (fun h149 => ctx.cL20 (r131 m) h7 (Seeds.swap_last h20) (Seeds.swap_last h149))

theorem t9481 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h32 : W32 m) (h49 : W49 m) (h54 : W54 m) (h65 : W65 m) (h66 : W66 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h190 : W190 m) : False :=
  branch13 m
    (fun h78 => ctx.cL1 (r201 m) (Seeds.swap_last h66) (Seeds.swap_last h78))
    (fun h79 => ctx.cL769 m h0 h7 h15 h27 h32 h65 h79)
    (fun h80 => ctx.cL753 (r2499 m) (Seeds.swap_last (Seeds.swap_first h75)) h190 (Seeds.swap_last h65) (Seeds.swap_last (Seeds.swap_first h107)) h80)
    (fun h81 => ctx.cL770 (r1448 m) (Seeds.swap_first h7) (Seeds.swap_first h15) h0 h81 (Seeds.swap_last (Seeds.swap_first h65)) h27 h32)
    (fun h82 => ctx.cL827 (r115 m) (Seeds.swap_last h54) h20 h49 h15 h7 (Seeds.swap_first h82))
    (fun h83 => ctx.cL756 (r1703 m) h75 (Seeds.swap_first h66) (Seeds.swap_last h65) h88 (Seeds.swap_last (Seeds.swap_first h83)) (Seeds.swap_last (Seeds.swap_first h107)))

theorem t9482 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h20 : W20 m) (h27 : W27 m) (h34 : W34 m) (h37 : W37 m) (h49 : W49 m) (h54 : W54 m) (h65 : W65 m) (h66 : W66 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h133 : W133 m) (h190 : W190 m) : False :=
  branch18 m
    (fun h108 => ctx.cL1 (r341 m) (Seeds.swap_last h37) (Seeds.swap_last h108))
    (fun h109 => ctx.cL776 (r114 m) (Seeds.swap_last h54) h20 h37 h34 h0 (Seeds.swap_last h109) h75 (Seeds.swap_last h133))
    (fun h110 => ctx.cL328 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_first h37) (Seeds.swap_last h34) h110 h49 (Seeds.swap_last (Seeds.swap_first h54)))
    (fun h111 => ctx.cL828 (r1703 m) h75 (Seeds.swap_first h66) (Seeds.swap_last h65) h190 h88 h111 (Seeds.swap_last (Seeds.swap_first h107)))
    (fun h112 => ctx.cL829 (r1703 m) h75 (Seeds.swap_last h65) h190 h88 h112 (Seeds.swap_last (Seeds.swap_first h107)))
    (fun h113 => ctx.cL360 (r2291 m) (Seeds.swap_first h27) (Seeds.swap_first h37) (Seeds.swap_last h34) (Seeds.swap_last (Seeds.swap_first h113)) h49)

theorem t9483 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h49 : W49 m) (h54 : W54 m) (h65 : W65 m) (h66 : W66 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h133 : W133 m) (h190 : W190 m) : False :=
  branch5 m
    (fun h30 => ctx.cL1 (r83 m) (Seeds.swap_last h30) h54)
    (fun h31 => ctx.cL1 (r257 m) h31 h37)
    (fun h32 => t9481 ctx m h0 h7 h15 h20 h27 h32 h49 h54 h65 h66 h75 h88 h107 h190)
    (fun h33 => ctx.cL1 (r969 m) h27 h33)
    (fun h34 => t9482 ctx m h0 h20 h27 h34 h37 h49 h54 h65 h66 h75 h88 h107 h133 h190)
    (fun h35 => ctx.cL617 (r966 m) h27 (Seeds.swap_last (Seeds.swap_first h0)) (Seeds.swap_last h35) (Seeds.swap_first h124) h15 h66)

theorem t9484 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h27 : W27 m) (h37 : W37 m) (h49 : W49 m) (h54 : W54 m) (h65 : W65 m) (h75 : W75 m) (h88 : W88 m) (h107 : W107 m) (h124 : W124 m) (h133 : W133 m) (h190 : W190 m) : False :=
  branch11 m
    (fun h66 => t9483 ctx m h0 h7 h15 h20 h27 h37 h49 h54 h65 h66 h75 h88 h107 h124 h133 h190)
    (fun h67 => ctx.cL437 (r114 m) (Seeds.swap_last h54) h20 h37 h15 h0 (Seeds.swap_last h67) (Seeds.swap_last h133))
    (fun h68 => ctx.cL830 (r723 m) (Seeds.swap_first h0) h15 h37 (Seeds.swap_first h54) h133 h68)
    (fun h69 => ctx.cL1 (r1697 m) h69 h75)
    (fun h70 => ctx.cL831 (r723 m) (Seeds.swap_first h0) h15 h20 (Seeds.swap_first h54) h70 h75)
    (fun h71 => ctx.cL832 (r114 m) (Seeds.swap_last h54) h20 h37 h15 h75 (Seeds.swap_first h71))

theorem t9485 (ctx : Inputs G) (m : Model G) (h0 : W0 m) (h7 : W7 m) (h15 : W15 m) (h20 : W20 m) (h37 : W37 m) (h49 : W49 m) (h57 : W57 m) (h75 : W75 m) (h88 : W88 m) (h133 : W133 m) (h144 : W144 m) : False :=
  branch25 m
    (fun h150 => ctx.cL1 (r953 m) (Seeds.swap_last h144) (Seeds.swap_last h150))
    (fun h151 => ctx.cL1 (r1297 m) (Seeds.swap_last h57) (Seeds.swap_last h151))
    (fun h152 => ctx.cL604 (r4347 m) (Seeds.swap_last (Seeds.swap_first h20)) (Seeds.swap_first h88) (Seeds.swap_last h49) (Seeds.swap_last h57) (Seeds.swap_first h152) h7)
    (fun h153 => ctx.cL834 (r1636 m) (Seeds.swap_last (Seeds.swap_first h15)) h153 h133 h75 h57 h37)
    (fun h154 => ctx.cL835 (r723 m) (Seeds.swap_first h0) h15 h20 h37 h57 h154 h75)
    (fun h155 => ctx.cL329 (r3817 m) (Seeds.swap_last (Seeds.swap_first h57)) h155 (Seeds.swap_last h15) (Seeds.swap_first h20))

theorem build (ctx : Inputs G) : Outputs G :=
  ⟨t9463 ctx, t9475 ctx, t9480 ctx, t9484 ctx, t9485 ctx⟩

end SevenDirections.Checked.B121
