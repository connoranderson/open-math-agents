import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c13605 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13607 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 9 → ¬ m.v 41 ≤ m.v 9 → False := neg_trans

theorem c13608 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 41 ≤ m.v 10 → False := neg_trans

theorem c13609 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 41 ≤ m.v 11 → False := neg_trans

theorem c13610 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c13611 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c13614 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13618 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13619 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c13626 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_trans

theorem c13628 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c13629 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c13630 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c13631 (m : Model) : m.v 41 ≤ m.v 17 → m.v 17 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13635 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c13636 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c13638 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c13639 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13642 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c13643 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13655 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c13656 (m : Model) : m.v 41 ≤ m.v 18 → m.v 18 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c13658 (m : Model) : m.v 41 ≤ m.v 19 → m.v 19 ≤ m.v 10 → ¬ m.v 41 ≤ m.v 10 → False := neg_trans

theorem c13662 (m : Model) : m.v 41 ≤ m.v 19 → m.v 19 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c13674 (m : Model) : m.v 41 ≤ m.v 19 → m.v 19 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13680 (m : Model) : m.v 41 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c13681 (m : Model) : m.v 41 ≤ m.v 19 → m.v 19 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13682 (m : Model) : m.v 41 ≤ m.v 19 → m.v 19 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c13684 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 10 → ¬ m.v 41 ≤ m.v 10 → False := neg_trans

theorem c13688 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c13689 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c13692 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 26 → ¬ m.v 41 ≤ m.v 26 → False := neg_trans

theorem c13694 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13700 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13706 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c13707 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13708 (m : Model) : m.v 41 ≤ m.v 20 → m.v 20 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c13715 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c13716 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c13717 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13718 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 41 ≤ m.v 26 → False := neg_trans

theorem c13719 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c13720 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13721 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c13733 (m : Model) : m.v 41 ≤ m.v 25 → m.v 25 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c13747 (m : Model) : m.v 41 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 41 ≤ m.v 68 → False := neg_trans

theorem c13759 (m : Model) : m.v 41 ≤ m.v 26 → m.v 26 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c13765 (m : Model) : m.v 41 ≤ m.v 27 → m.v 27 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c13768 (m : Model) : m.v 41 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13769 (m : Model) : m.v 41 ≤ m.v 27 → m.v 27 ≤ m.v 25 → ¬ m.v 41 ≤ m.v 25 → False := neg_trans

theorem c13771 (m : Model) : m.v 41 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13777 (m : Model) : m.v 41 ≤ m.v 27 → m.v 27 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13778 (m : Model) : m.v 41 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 41 ≤ m.v 124 → False := neg_trans

theorem c13785 (m : Model) : m.v 41 ≤ m.v 27 → m.v 27 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c13818 (m : Model) : m.v 41 ≤ m.v 34 → m.v 34 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c13819 (m : Model) : m.v 41 ≤ m.v 34 → m.v 34 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c13829 (m : Model) : m.v 41 ≤ m.v 34 → m.v 34 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13830 (m : Model) : m.v 41 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_trans

theorem c13833 (m : Model) : m.v 41 ≤ m.v 34 → m.v 34 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c13836 (m : Model) : m.v 41 ≤ m.v 34 → m.v 34 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13841 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c13842 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c13845 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c13846 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13847 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 41 ≤ m.v 26 → False := neg_trans

theorem c13848 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13854 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13855 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 124 → ¬ m.v 41 ≤ m.v 124 → False := neg_trans

theorem c13859 (m : Model) : m.v 41 ≤ m.v 68 → m.v 68 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c13866 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c13867 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c13869 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c13871 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13873 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c13874 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 68 → ¬ m.v 41 ≤ m.v 68 → False := neg_trans

theorem c13879 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13884 (m : Model) : m.v 41 ≤ m.v 69 → m.v 69 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c13891 (m : Model) : m.v 41 ≤ m.v 75 → m.v 75 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c13892 (m : Model) : m.v 41 ≤ m.v 75 → m.v 75 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c13894 (m : Model) : m.v 41 ≤ m.v 75 → m.v 75 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c13896 (m : Model) : m.v 41 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 41 ≤ m.v 26 → False := neg_trans

theorem c13897 (m : Model) : m.v 41 ≤ m.v 75 → m.v 75 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c13898 (m : Model) : m.v 41 ≤ m.v 75 → m.v 75 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13912 (m : Model) : m.v 41 ≤ m.v 75 → m.v 75 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c13917 (m : Model) : m.v 41 ≤ m.v 76 → m.v 76 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c13919 (m : Model) : m.v 41 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13922 (m : Model) : m.v 41 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c13930 (m : Model) : m.v 41 ≤ m.v 76 → m.v 76 ≤ m.v 124 → ¬ m.v 41 ≤ m.v 124 → False := neg_trans

theorem c13941 (m : Model) : m.v 41 ≤ m.v 82 → m.v 82 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c13947 (m : Model) : m.v 41 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13953 (m : Model) : m.v 41 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 41 ≤ m.v 83 → False := neg_trans

theorem c13954 (m : Model) : m.v 41 ≤ m.v 82 → m.v 82 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13969 (m : Model) : m.v 41 ≤ m.v 83 → m.v 83 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13973 (m : Model) : m.v 41 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c13979 (m : Model) : m.v 41 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13986 (m : Model) : m.v 41 ≤ m.v 83 → m.v 83 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13989 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 10 → ¬ m.v 41 ≤ m.v 10 → False := neg_trans

theorem c13994 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c13996 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c13998 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c14005 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 124 → ¬ m.v 41 ≤ m.v 124 → False := neg_trans

theorem c14007 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_trans

theorem c14008 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 41 ≤ m.v 132 → False := neg_trans

theorem c14010 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c14011 (m : Model) : m.v 41 ≤ m.v 90 → m.v 90 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c14016 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c14019 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c14022 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 41 ≤ m.v 26 → False := neg_trans

theorem c14023 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c14024 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c14025 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 68 → ¬ m.v 41 ≤ m.v 68 → False := neg_trans

theorem c14027 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 75 → ¬ m.v 41 ≤ m.v 75 → False := neg_trans

theorem c14028 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 76 → ¬ m.v 41 ≤ m.v 76 → False := neg_trans

theorem c14031 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_trans

theorem c14032 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_trans

theorem c14038 (m : Model) : m.v 41 ≤ m.v 124 → m.v 124 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c14041 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c14045 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c14048 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c14049 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c14053 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 41 ≤ m.v 76 → False := neg_trans

theorem c14054 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 41 ≤ m.v 83 → False := neg_trans

theorem c14057 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_trans

theorem c14059 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c14062 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c14063 (m : Model) : m.v 41 ≤ m.v 125 → m.v 125 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c14065 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 11 → ¬ m.v 41 ≤ m.v 11 → False := neg_trans

theorem c14066 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c14069 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c14070 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c14073 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c14074 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c14079 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 83 → ¬ m.v 41 ≤ m.v 83 → False := neg_trans

theorem c14080 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c14083 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 41 ≤ m.v 132 → False := neg_trans

theorem c14085 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c14086 (m : Model) : m.v 41 ≤ m.v 131 → m.v 131 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c14090 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 11 → ¬ m.v 41 ≤ m.v 11 → False := neg_trans

theorem c14091 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c14092 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c14099 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c14101 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 69 → ¬ m.v 41 ≤ m.v 69 → False := neg_trans

theorem c14104 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 41 ≤ m.v 83 → False := neg_trans

theorem c14105 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c14107 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_trans

theorem c14109 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c14110 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c14111 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c14112 (m : Model) : m.v 41 ≤ m.v 132 → m.v 132 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c14115 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c14117 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c14118 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c14122 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c14123 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c14124 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c14136 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c14137 (m : Model) : m.v 41 ≤ m.v 139 → m.v 139 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c14140 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 10 → ¬ m.v 41 ≤ m.v 10 → False := neg_trans

theorem c14141 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 41 ≤ m.v 11 → False := neg_trans

theorem c14142 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c14143 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c14145 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c14147 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 26 → ¬ m.v 41 ≤ m.v 26 → False := neg_trans

theorem c14148 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 41 ≤ m.v 27 → False := neg_trans

theorem c14149 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c14150 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c14153 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 41 ≤ m.v 76 → False := neg_trans

theorem c14155 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 41 ≤ m.v 83 → False := neg_trans

theorem c14156 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c14158 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_trans

theorem c14160 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 41 ≤ m.v 132 → False := neg_trans

theorem c14161 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c14162 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c14163 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c14164 (m : Model) : m.v 41 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c14165 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 10 → ¬ m.v 41 ≤ m.v 10 → False := neg_trans

theorem c14166 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 41 ≤ m.v 11 → False := neg_trans

theorem c14167 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c14168 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c14169 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c14170 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 41 ≤ m.v 20 → False := neg_trans

theorem c14172 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 26 → ¬ m.v 41 ≤ m.v 26 → False := neg_trans

theorem c14174 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c14176 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 69 → ¬ m.v 41 ≤ m.v 69 → False := neg_trans

theorem c14177 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 75 → ¬ m.v 41 ≤ m.v 75 → False := neg_trans

theorem c14179 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 82 → ¬ m.v 41 ≤ m.v 82 → False := neg_trans

theorem c14181 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c14182 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 124 → ¬ m.v 41 ≤ m.v 124 → False := neg_trans

theorem c14184 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_trans

theorem c14186 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c14188 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c14189 (m : Model) : m.v 41 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 41 ≤ m.v 237 → False := neg_trans

theorem c14191 (m : Model) : m.v 41 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 41 ≤ m.v 12 → False := neg_trans

theorem c14192 (m : Model) : m.v 41 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c14193 (m : Model) : m.v 41 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c14196 (m : Model) : m.v 41 ≤ m.v 188 → m.v 188 ≤ m.v 25 → ¬ m.v 41 ≤ m.v 25 → False := neg_trans

theorem c14199 (m : Model) : m.v 41 ≤ m.v 188 → m.v 188 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c14200 (m : Model) : m.v 41 ≤ m.v 188 → m.v 188 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c14219 (m : Model) : m.v 41 ≤ m.v 237 → m.v 237 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c14235 (m : Model) : m.v 41 ≤ m.v 237 → m.v 237 ≤ m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_trans

theorem c14253 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 67 → ¬ m.v 66 ≤ m.v 67 → False := neg_trans

theorem c14254 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 68 → ¬ m.v 66 ≤ m.v 68 → False := neg_trans

theorem c14255 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 69 → ¬ m.v 66 ≤ m.v 69 → False := neg_trans

theorem c14256 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 74 → ¬ m.v 66 ≤ m.v 74 → False := neg_trans

theorem c14257 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 75 → ¬ m.v 66 ≤ m.v 75 → False := neg_trans

theorem c14258 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 76 → ¬ m.v 66 ≤ m.v 76 → False := neg_trans

theorem c14261 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 90 → ¬ m.v 66 ≤ m.v 90 → False := neg_trans

theorem c14262 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 123 → ¬ m.v 66 ≤ m.v 123 → False := neg_trans

theorem c14263 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 124 → ¬ m.v 66 ≤ m.v 124 → False := neg_trans

theorem c14264 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 125 → ¬ m.v 66 ≤ m.v 125 → False := neg_trans

theorem c14267 (m : Model) : m.v 66 ≤ m.v 9 → m.v 9 ≤ m.v 139 → ¬ m.v 66 ≤ m.v 139 → False := neg_trans

theorem c14270 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 12 → ¬ m.v 66 ≤ m.v 12 → False := neg_trans

theorem c14271 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 13 → ¬ m.v 66 ≤ m.v 13 → False := neg_trans

theorem c14279 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 67 → ¬ m.v 66 ≤ m.v 67 → False := neg_trans

theorem c14280 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 68 → ¬ m.v 66 ≤ m.v 68 → False := neg_trans

theorem c14281 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 69 → ¬ m.v 66 ≤ m.v 69 → False := neg_trans

theorem c14282 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 74 → ¬ m.v 66 ≤ m.v 74 → False := neg_trans

theorem c14287 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 90 → ¬ m.v 66 ≤ m.v 90 → False := neg_trans

theorem c14288 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 123 → ¬ m.v 66 ≤ m.v 123 → False := neg_trans

theorem c14289 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 124 → ¬ m.v 66 ≤ m.v 124 → False := neg_trans

theorem c14290 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 125 → ¬ m.v 66 ≤ m.v 125 → False := neg_trans

theorem c14291 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 66 ≤ m.v 180 → False := neg_trans

theorem c14292 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 66 ≤ m.v 181 → False := neg_trans

theorem c14293 (m : Model) : m.v 66 ≤ m.v 10 → m.v 10 ≤ m.v 188 → ¬ m.v 66 ≤ m.v 188 → False := neg_trans

theorem c14296 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 12 → ¬ m.v 66 ≤ m.v 12 → False := neg_trans

theorem c14300 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 19 → ¬ m.v 66 ≤ m.v 19 → False := neg_trans

theorem c14303 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 26 → ¬ m.v 66 ≤ m.v 26 → False := neg_trans

theorem c14304 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 27 → ¬ m.v 66 ≤ m.v 27 → False := neg_trans

theorem c14306 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 66 ≤ m.v 68 → False := neg_trans

theorem c14307 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 69 → ¬ m.v 66 ≤ m.v 69 → False := neg_trans

theorem c14309 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 75 → ¬ m.v 66 ≤ m.v 75 → False := neg_trans

theorem c14310 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 76 → ¬ m.v 66 ≤ m.v 76 → False := neg_trans

theorem c14313 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 90 → ¬ m.v 66 ≤ m.v 90 → False := neg_trans

theorem c14317 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 180 → ¬ m.v 66 ≤ m.v 180 → False := neg_trans

theorem c14318 (m : Model) : m.v 66 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 66 ≤ m.v 181 → False := neg_trans

theorem c14321 (m : Model) : m.v 66 ≤ m.v 12 → m.v 12 ≤ m.v 11 → ¬ m.v 66 ≤ m.v 11 → False := neg_trans

theorem c14322 (m : Model) : m.v 66 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 66 ≤ m.v 13 → False := neg_trans

theorem c14324 (m : Model) : m.v 66 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 66 ≤ m.v 18 → False := neg_trans

theorem c14326 (m : Model) : m.v 66 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 66 ≤ m.v 20 → False := neg_trans

theorem c14329 (m : Model) : m.v 66 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 66 ≤ m.v 27 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
