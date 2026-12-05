import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c16468 (m : Model) : m.v 68 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 68 ≤ m.v 83 → False := neg_trans

theorem c16469 (m : Model) : m.v 68 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 68 ≤ m.v 90 → False := neg_trans

theorem c16474 (m : Model) : m.v 68 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 68 ≤ m.v 132 → False := neg_trans

theorem c16475 (m : Model) : m.v 68 ≤ m.v 180 → m.v 180 ≤ m.v 139 → ¬ m.v 68 ≤ m.v 139 → False := neg_trans

theorem c16554 (m : Model) : m.v 69 ≤ m.v 10 → m.v 10 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c16561 (m : Model) : m.v 69 ≤ m.v 10 → m.v 10 ≤ m.v 20 → ¬ m.v 69 ≤ m.v 20 → False := neg_trans

theorem c16567 (m : Model) : m.v 69 ≤ m.v 10 → m.v 10 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16572 (m : Model) : m.v 69 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c16573 (m : Model) : m.v 69 ≤ m.v 10 → m.v 10 ≤ m.v 90 → ¬ m.v 69 ≤ m.v 90 → False := neg_trans

theorem c16581 (m : Model) : m.v 69 ≤ m.v 11 → m.v 11 ≤ m.v 12 → ¬ m.v 69 ≤ m.v 12 → False := neg_trans

theorem c16582 (m : Model) : m.v 69 ≤ m.v 11 → m.v 11 ≤ m.v 13 → ¬ m.v 69 ≤ m.v 13 → False := neg_trans

theorem c16586 (m : Model) : m.v 69 ≤ m.v 11 → m.v 11 ≤ m.v 20 → ¬ m.v 69 ≤ m.v 20 → False := neg_trans

theorem c16592 (m : Model) : m.v 69 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16607 (m : Model) : m.v 69 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 69 ≤ m.v 13 → False := neg_trans

theorem c16616 (m : Model) : m.v 69 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 69 ≤ m.v 67 → False := neg_trans

theorem c16622 (m : Model) : m.v 69 ≤ m.v 12 → m.v 12 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c16632 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 12 → ¬ m.v 69 ≤ m.v 12 → False := neg_trans

theorem c16639 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c16640 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 66 → ¬ m.v 69 ≤ m.v 66 → False := neg_trans

theorem c16642 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16648 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 90 → ¬ m.v 69 ≤ m.v 90 → False := neg_trans

theorem c16651 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 69 ≤ m.v 139 → False := neg_trans

theorem c16652 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 69 ≤ m.v 181 → False := neg_trans

theorem c16654 (m : Model) : m.v 69 ≤ m.v 13 → m.v 13 ≤ m.v 237 → ¬ m.v 69 ≤ m.v 237 → False := neg_trans

theorem c16662 (m : Model) : m.v 69 ≤ m.v 17 → m.v 17 ≤ m.v 20 → ¬ m.v 69 ≤ m.v 20 → False := neg_trans

theorem c16668 (m : Model) : m.v 69 ≤ m.v 17 → m.v 17 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16676 (m : Model) : m.v 69 ≤ m.v 17 → m.v 17 ≤ m.v 132 → ¬ m.v 69 ≤ m.v 132 → False := neg_trans

theorem c16677 (m : Model) : m.v 69 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 69 ≤ m.v 139 → False := neg_trans

theorem c16680 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c16682 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 11 → ¬ m.v 69 ≤ m.v 11 → False := neg_trans

theorem c16684 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 13 → ¬ m.v 69 ≤ m.v 13 → False := neg_trans

theorem c16688 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 69 ≤ m.v 27 → False := neg_trans

theorem c16691 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 69 ≤ m.v 66 → False := neg_trans

theorem c16693 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16695 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 82 → ¬ m.v 69 ≤ m.v 82 → False := neg_trans

theorem c16697 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 123 → ¬ m.v 69 ≤ m.v 123 → False := neg_trans

theorem c16698 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 124 → ¬ m.v 69 ≤ m.v 124 → False := neg_trans

theorem c16699 (m : Model) : m.v 69 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c16708 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 69 ≤ m.v 12 → False := neg_trans

theorem c16711 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 18 → ¬ m.v 69 ≤ m.v 18 → False := neg_trans

theorem c16713 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 69 ≤ m.v 27 → False := neg_trans

theorem c16720 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 82 → ¬ m.v 69 ≤ m.v 82 → False := neg_trans

theorem c16722 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 69 ≤ m.v 123 → False := neg_trans

theorem c16724 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c16725 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_trans

theorem c16726 (m : Model) : m.v 69 ≤ m.v 19 → m.v 19 ≤ m.v 132 → ¬ m.v 69 ≤ m.v 132 → False := neg_trans

theorem c16731 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 10 → ¬ m.v 69 ≤ m.v 10 → False := neg_trans

theorem c16733 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 12 → ¬ m.v 69 ≤ m.v 12 → False := neg_trans

theorem c16735 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 17 → ¬ m.v 69 ≤ m.v 17 → False := neg_trans

theorem c16739 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 69 ≤ m.v 34 → False := neg_trans

theorem c16740 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c16742 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 67 → ¬ m.v 69 ≤ m.v 67 → False := neg_trans

theorem c16743 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16744 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c16745 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c16746 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 90 → ¬ m.v 69 ≤ m.v 90 → False := neg_trans

theorem c16748 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 124 → ¬ m.v 69 ≤ m.v 124 → False := neg_trans

theorem c16750 (m : Model) : m.v 69 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_trans

theorem c16759 (m : Model) : m.v 69 ≤ m.v 27 → m.v 27 ≤ m.v 12 → ¬ m.v 69 ≤ m.v 12 → False := neg_trans

theorem c16762 (m : Model) : m.v 69 ≤ m.v 27 → m.v 27 ≤ m.v 18 → ¬ m.v 69 ≤ m.v 18 → False := neg_trans

theorem c16767 (m : Model) : m.v 69 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 69 ≤ m.v 66 → False := neg_trans

theorem c16769 (m : Model) : m.v 69 ≤ m.v 27 → m.v 27 ≤ m.v 75 → ¬ m.v 69 ≤ m.v 75 → False := neg_trans

theorem c16771 (m : Model) : m.v 69 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c16774 (m : Model) : m.v 69 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 69 ≤ m.v 124 → False := neg_trans

theorem c16776 (m : Model) : m.v 69 ≤ m.v 27 → m.v 27 ≤ m.v 132 → ¬ m.v 69 ≤ m.v 132 → False := neg_trans

theorem c16790 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 27 → ¬ m.v 69 ≤ m.v 27 → False := neg_trans

theorem c16791 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c16793 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 74 → ¬ m.v 69 ≤ m.v 74 → False := neg_trans

theorem c16794 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c16797 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 90 → ¬ m.v 69 ≤ m.v 90 → False := neg_trans

theorem c16798 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 69 ≤ m.v 123 → False := neg_trans

theorem c16799 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c16800 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_trans

theorem c16803 (m : Model) : m.v 69 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 69 ≤ m.v 181 → False := neg_trans

theorem c16806 (m : Model) : m.v 69 ≤ m.v 41 → m.v 41 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c16815 (m : Model) : m.v 69 ≤ m.v 41 → m.v 41 ≤ m.v 27 → ¬ m.v 69 ≤ m.v 27 → False := neg_trans

theorem c16817 (m : Model) : m.v 69 ≤ m.v 41 → m.v 41 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16819 (m : Model) : m.v 69 ≤ m.v 41 → m.v 41 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c16824 (m : Model) : m.v 69 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c16825 (m : Model) : m.v 69 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_trans

theorem c16834 (m : Model) : m.v 69 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 69 ≤ m.v 12 → False := neg_trans

theorem c16837 (m : Model) : m.v 69 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 69 ≤ m.v 18 → False := neg_trans

theorem c16838 (m : Model) : m.v 69 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 69 ≤ m.v 19 → False := neg_trans

theorem c16840 (m : Model) : m.v 69 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 69 ≤ m.v 27 → False := neg_trans

theorem c16853 (m : Model) : m.v 69 ≤ m.v 66 → m.v 66 ≤ m.v 132 → ¬ m.v 69 ≤ m.v 132 → False := neg_trans

theorem c16855 (m : Model) : m.v 69 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 69 ≤ m.v 181 → False := neg_trans

theorem c16864 (m : Model) : m.v 69 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 69 ≤ m.v 19 → False := neg_trans

theorem c16866 (m : Model) : m.v 69 ≤ m.v 67 → m.v 67 ≤ m.v 34 → ¬ m.v 69 ≤ m.v 34 → False := neg_trans

theorem c16871 (m : Model) : m.v 69 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c16877 (m : Model) : m.v 69 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c16889 (m : Model) : m.v 69 ≤ m.v 68 → m.v 68 ≤ m.v 18 → ¬ m.v 69 ≤ m.v 18 → False := neg_trans

theorem c16890 (m : Model) : m.v 69 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 69 ≤ m.v 19 → False := neg_trans

theorem c16897 (m : Model) : m.v 69 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c16899 (m : Model) : m.v 69 ≤ m.v 68 → m.v 68 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c16901 (m : Model) : m.v 69 ≤ m.v 68 → m.v 68 ≤ m.v 123 → ¬ m.v 69 ≤ m.v 123 → False := neg_trans

theorem c16903 (m : Model) : m.v 69 ≤ m.v 68 → m.v 68 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c16905 (m : Model) : m.v 69 ≤ m.v 68 → m.v 68 ≤ m.v 132 → ¬ m.v 69 ≤ m.v 132 → False := neg_trans

theorem c16919 (m : Model) : m.v 69 ≤ m.v 74 → m.v 74 ≤ m.v 67 → ¬ m.v 69 ≤ m.v 67 → False := neg_trans

theorem c16920 (m : Model) : m.v 69 ≤ m.v 74 → m.v 74 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16921 (m : Model) : m.v 69 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 69 ≤ m.v 75 → False := neg_trans

theorem c16922 (m : Model) : m.v 69 ≤ m.v 74 → m.v 74 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c16924 (m : Model) : m.v 69 ≤ m.v 74 → m.v 74 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c16934 (m : Model) : m.v 69 ≤ m.v 75 → m.v 75 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c16945 (m : Model) : m.v 69 ≤ m.v 75 → m.v 75 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16947 (m : Model) : m.v 69 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c16959 (m : Model) : m.v 69 ≤ m.v 76 → m.v 76 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c16965 (m : Model) : m.v 69 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 69 ≤ m.v 20 → False := neg_trans

theorem c16967 (m : Model) : m.v 69 ≤ m.v 76 → m.v 76 ≤ m.v 34 → ¬ m.v 69 ≤ m.v 34 → False := neg_trans

theorem c16968 (m : Model) : m.v 69 ≤ m.v 76 → m.v 76 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c16971 (m : Model) : m.v 69 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16977 (m : Model) : m.v 69 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 69 ≤ m.v 123 → False := neg_trans

theorem c16978 (m : Model) : m.v 69 ≤ m.v 76 → m.v 76 ≤ m.v 124 → ¬ m.v 69 ≤ m.v 124 → False := neg_trans

theorem c16990 (m : Model) : m.v 69 ≤ m.v 82 → m.v 82 ≤ m.v 18 → ¬ m.v 69 ≤ m.v 18 → False := neg_trans

theorem c16996 (m : Model) : m.v 69 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c16999 (m : Model) : m.v 69 ≤ m.v 82 → m.v 82 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c17000 (m : Model) : m.v 69 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c17010 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c17011 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 10 → ¬ m.v 69 ≤ m.v 10 → False := neg_trans

theorem c17015 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 18 → ¬ m.v 69 ≤ m.v 18 → False := neg_trans

theorem c17018 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 69 ≤ m.v 34 → False := neg_trans

theorem c17020 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 69 ≤ m.v 66 → False := neg_trans

theorem c17022 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c17027 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 69 ≤ m.v 90 → False := neg_trans

theorem c17028 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 69 ≤ m.v 123 → False := neg_trans

theorem c17029 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c17030 (m : Model) : m.v 69 ≤ m.v 83 → m.v 83 ≤ m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_trans

theorem c17036 (m : Model) : m.v 69 ≤ m.v 90 → m.v 90 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c17041 (m : Model) : m.v 69 ≤ m.v 90 → m.v 90 ≤ m.v 19 → ¬ m.v 69 ≤ m.v 19 → False := neg_trans

theorem c17045 (m : Model) : m.v 69 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c17046 (m : Model) : m.v 69 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 69 ≤ m.v 66 → False := neg_trans

theorem c17055 (m : Model) : m.v 69 ≤ m.v 90 → m.v 90 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c17057 (m : Model) : m.v 69 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 69 ≤ m.v 132 → False := neg_trans

theorem c17060 (m : Model) : m.v 69 ≤ m.v 90 → m.v 90 ≤ m.v 188 → ¬ m.v 69 ≤ m.v 188 → False := neg_trans

theorem c17068 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 20 → ¬ m.v 69 ≤ m.v 20 → False := neg_trans

theorem c17070 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 34 → ¬ m.v 69 ≤ m.v 34 → False := neg_trans

theorem c17072 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 67 → ¬ m.v 69 ≤ m.v 67 → False := neg_trans

theorem c17073 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c17074 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 69 ≤ m.v 74 → False := neg_trans

theorem c17075 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 75 → ¬ m.v 69 ≤ m.v 75 → False := neg_trans

theorem c17076 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 76 → ¬ m.v 69 ≤ m.v 76 → False := neg_trans

theorem c17077 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 82 → ¬ m.v 69 ≤ m.v 82 → False := neg_trans

theorem c17078 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 83 → ¬ m.v 69 ≤ m.v 83 → False := neg_trans

theorem c17079 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 124 → ¬ m.v 69 ≤ m.v 124 → False := neg_trans

theorem c17080 (m : Model) : m.v 69 ≤ m.v 123 → m.v 123 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c17087 (m : Model) : m.v 69 ≤ m.v 124 → m.v 124 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c17095 (m : Model) : m.v 69 ≤ m.v 124 → m.v 124 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c17098 (m : Model) : m.v 69 ≤ m.v 124 → m.v 124 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c17105 (m : Model) : m.v 69 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c17106 (m : Model) : m.v 69 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_trans

theorem c17112 (m : Model) : m.v 69 ≤ m.v 125 → m.v 125 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c17119 (m : Model) : m.v 69 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 69 ≤ m.v 27 → False := neg_trans

theorem c17124 (m : Model) : m.v 69 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c17129 (m : Model) : m.v 69 ≤ m.v 125 → m.v 125 ≤ m.v 90 → ¬ m.v 69 ≤ m.v 90 → False := neg_trans

theorem c17134 (m : Model) : m.v 69 ≤ m.v 125 → m.v 125 ≤ m.v 139 → ¬ m.v 69 ≤ m.v 139 → False := neg_trans

theorem c17146 (m : Model) : m.v 69 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c17149 (m : Model) : m.v 69 ≤ m.v 131 → m.v 131 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c17157 (m : Model) : m.v 69 ≤ m.v 131 → m.v 131 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c17158 (m : Model) : m.v 69 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 69 ≤ m.v 132 → False := neg_trans

theorem c17163 (m : Model) : m.v 69 ≤ m.v 132 → m.v 132 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c17166 (m : Model) : m.v 69 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 69 ≤ m.v 17 → False := neg_trans

theorem c17167 (m : Model) : m.v 69 ≤ m.v 132 → m.v 132 ≤ m.v 18 → ¬ m.v 69 ≤ m.v 18 → False := neg_trans

theorem c17175 (m : Model) : m.v 69 ≤ m.v 132 → m.v 132 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c17187 (m : Model) : m.v 69 ≤ m.v 132 → m.v 132 ≤ m.v 188 → ¬ m.v 69 ≤ m.v 188 → False := neg_trans

theorem c17188 (m : Model) : m.v 69 ≤ m.v 132 → m.v 132 ≤ m.v 237 → ¬ m.v 69 ≤ m.v 237 → False := neg_trans

theorem c17189 (m : Model) : m.v 69 ≤ m.v 139 → m.v 139 ≤ m.v 9 → ¬ m.v 69 ≤ m.v 9 → False := neg_trans

theorem c17195 (m : Model) : m.v 69 ≤ m.v 139 → m.v 139 ≤ m.v 20 → ¬ m.v 69 ≤ m.v 20 → False := neg_trans

theorem c17198 (m : Model) : m.v 69 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 69 ≤ m.v 41 → False := neg_trans

theorem c17222 (m : Model) : m.v 69 ≤ m.v 181 → m.v 181 ≤ m.v 34 → ¬ m.v 69 ≤ m.v 34 → False := neg_trans

theorem c17224 (m : Model) : m.v 69 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 69 ≤ m.v 66 → False := neg_trans

theorem c17225 (m : Model) : m.v 69 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 69 ≤ m.v 67 → False := neg_trans

theorem c17231 (m : Model) : m.v 69 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 69 ≤ m.v 90 → False := neg_trans

theorem c17234 (m : Model) : m.v 69 ≤ m.v 181 → m.v 181 ≤ m.v 125 → ¬ m.v 69 ≤ m.v 125 → False := neg_trans

theorem c17237 (m : Model) : m.v 69 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 69 ≤ m.v 139 → False := neg_trans

theorem c17254 (m : Model) : m.v 69 ≤ m.v 188 → m.v 188 ≤ m.v 82 → ¬ m.v 69 ≤ m.v 82 → False := neg_trans

theorem c17260 (m : Model) : m.v 69 ≤ m.v 188 → m.v 188 ≤ m.v 131 → ¬ m.v 69 ≤ m.v 131 → False := neg_trans

theorem c17274 (m : Model) : m.v 69 ≤ m.v 237 → m.v 237 ≤ m.v 67 → ¬ m.v 69 ≤ m.v 67 → False := neg_trans

theorem c17275 (m : Model) : m.v 69 ≤ m.v 237 → m.v 237 ≤ m.v 68 → ¬ m.v 69 ≤ m.v 68 → False := neg_trans

theorem c17341 (m : Model) : m.v 74 ≤ m.v 11 → m.v 11 ≤ m.v 9 → ¬ m.v 74 ≤ m.v 9 → False := neg_trans

theorem c17353 (m : Model) : m.v 74 ≤ m.v 11 → m.v 11 ≤ m.v 67 → ¬ m.v 74 ≤ m.v 67 → False := neg_trans

theorem c17364 (m : Model) : m.v 74 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 74 ≤ m.v 180 → False := neg_trans

theorem c17370 (m : Model) : m.v 74 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17373 (m : Model) : m.v 74 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 74 ≤ m.v 25 → False := neg_trans

theorem c17386 (m : Model) : m.v 74 ≤ m.v 12 → m.v 12 ≤ m.v 90 → ¬ m.v 74 ≤ m.v 90 → False := neg_trans

theorem c17411 (m : Model) : m.v 74 ≤ m.v 13 → m.v 13 ≤ m.v 90 → ¬ m.v 74 ≤ m.v 90 → False := neg_trans

theorem c17445 (m : Model) : m.v 74 ≤ m.v 18 → m.v 18 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17446 (m : Model) : m.v 74 ≤ m.v 18 → m.v 18 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17458 (m : Model) : m.v 74 ≤ m.v 18 → m.v 18 ≤ m.v 83 → ¬ m.v 74 ≤ m.v 83 → False := neg_trans

theorem c17461 (m : Model) : m.v 74 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17463 (m : Model) : m.v 74 ≤ m.v 18 → m.v 18 ≤ m.v 132 → ¬ m.v 74 ≤ m.v 132 → False := neg_trans

theorem c17472 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 17 → ¬ m.v 74 ≤ m.v 17 → False := neg_trans

theorem c17473 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 74 ≤ m.v 18 → False := neg_trans

theorem c17475 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 74 ≤ m.v 27 → False := neg_trans

theorem c17476 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 74 ≤ m.v 33 → False := neg_trans

theorem c17478 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 66 → ¬ m.v 74 ≤ m.v 66 → False := neg_trans

theorem c17479 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 74 ≤ m.v 67 → False := neg_trans

theorem c17480 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 75 → ¬ m.v 74 ≤ m.v 75 → False := neg_trans

theorem c17481 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 74 ≤ m.v 76 → False := neg_trans

theorem c17482 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 74 ≤ m.v 82 → False := neg_trans

theorem c17483 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 83 → ¬ m.v 74 ≤ m.v 83 → False := neg_trans

theorem c17486 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17487 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 74 ≤ m.v 131 → False := neg_trans

theorem c17491 (m : Model) : m.v 74 ≤ m.v 25 → m.v 25 ≤ m.v 188 → ¬ m.v 74 ≤ m.v 188 → False := neg_trans

theorem c17501 (m : Model) : m.v 74 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 74 ≤ m.v 27 → False := neg_trans

theorem c17505 (m : Model) : m.v 74 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 74 ≤ m.v 68 → False := neg_trans

theorem c17509 (m : Model) : m.v 74 ≤ m.v 26 → m.v 26 ≤ m.v 90 → ¬ m.v 74 ≤ m.v 90 → False := neg_trans

theorem c17510 (m : Model) : m.v 74 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 74 ≤ m.v 123 → False := neg_trans

theorem c17515 (m : Model) : m.v 74 ≤ m.v 26 → m.v 26 ≤ m.v 181 → ¬ m.v 74 ≤ m.v 181 → False := neg_trans

theorem c17521 (m : Model) : m.v 74 ≤ m.v 27 → m.v 27 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17533 (m : Model) : m.v 74 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 74 ≤ m.v 83 → False := neg_trans

theorem c17539 (m : Model) : m.v 74 ≤ m.v 27 → m.v 27 ≤ m.v 180 → ¬ m.v 74 ≤ m.v 180 → False := neg_trans

theorem c17545 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 11 → ¬ m.v 74 ≤ m.v 11 → False := neg_trans

theorem c17546 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17547 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17549 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 18 → ¬ m.v 74 ≤ m.v 18 → False := neg_trans

theorem c17552 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 74 ≤ m.v 27 → False := neg_trans

theorem c17553 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 74 ≤ m.v 34 → False := neg_trans

theorem c17556 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 74 ≤ m.v 75 → False := neg_trans

theorem c17560 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 74 ≤ m.v 123 → False := neg_trans

theorem c17562 (m : Model) : m.v 74 ≤ m.v 33 → m.v 33 ≤ m.v 131 → ¬ m.v 74 ≤ m.v 131 → False := neg_trans

theorem c17581 (m : Model) : m.v 74 ≤ m.v 34 → m.v 34 ≤ m.v 76 → ¬ m.v 74 ≤ m.v 76 → False := neg_trans

theorem c17585 (m : Model) : m.v 74 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 74 ≤ m.v 123 → False := neg_trans

theorem c17586 (m : Model) : m.v 74 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17593 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 9 → ¬ m.v 74 ≤ m.v 9 → False := neg_trans

theorem c17594 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 74 ≤ m.v 10 → False := neg_trans

theorem c17597 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17598 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 74 ≤ m.v 17 → False := neg_trans

theorem c17608 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 74 ≤ m.v 82 → False := neg_trans

theorem c17609 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 74 ≤ m.v 83 → False := neg_trans

theorem c17614 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 74 ≤ m.v 131 → False := neg_trans

theorem c17615 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 132 → ¬ m.v 74 ≤ m.v 132 → False := neg_trans

theorem c17617 (m : Model) : m.v 74 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 74 ≤ m.v 181 → False := neg_trans

theorem c17622 (m : Model) : m.v 74 ≤ m.v 67 → m.v 67 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17623 (m : Model) : m.v 74 ≤ m.v 67 → m.v 67 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17632 (m : Model) : m.v 74 ≤ m.v 67 → m.v 67 ≤ m.v 75 → ¬ m.v 74 ≤ m.v 75 → False := neg_trans

theorem c17633 (m : Model) : m.v 74 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 74 ≤ m.v 76 → False := neg_trans

theorem c17639 (m : Model) : m.v 74 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 74 ≤ m.v 125 → False := neg_trans

theorem c17643 (m : Model) : m.v 74 ≤ m.v 67 → m.v 67 ≤ m.v 181 → ¬ m.v 74 ≤ m.v 181 → False := neg_trans

theorem c17648 (m : Model) : m.v 74 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 74 ≤ m.v 12 → False := neg_trans

theorem c17649 (m : Model) : m.v 74 ≤ m.v 68 → m.v 68 ≤ m.v 13 → ¬ m.v 74 ≤ m.v 13 → False := neg_trans

theorem c17656 (m : Model) : m.v 74 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 74 ≤ m.v 69 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
