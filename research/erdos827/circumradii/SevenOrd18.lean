import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c12761 (m : Model) : m.v 34 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c12766 (m : Model) : m.v 34 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c12768 (m : Model) : m.v 34 ≤ m.v 11 → m.v 11 ≤ m.v 9 → ¬ m.v 34 ≤ m.v 9 → False := neg_trans

theorem c12789 (m : Model) : m.v 34 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 34 ≤ m.v 131 → False := neg_trans

theorem c12790 (m : Model) : m.v 34 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c12792 (m : Model) : m.v 34 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c12797 (m : Model) : m.v 34 ≤ m.v 12 → m.v 12 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans

theorem c12799 (m : Model) : m.v 34 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 34 ≤ m.v 18 → False := neg_trans

theorem c12801 (m : Model) : m.v 34 ≤ m.v 12 → m.v 12 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c12812 (m : Model) : m.v 34 ≤ m.v 12 → m.v 12 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c12816 (m : Model) : m.v 34 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c12819 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 9 → ¬ m.v 34 ≤ m.v 9 → False := neg_trans

theorem c12820 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 10 → ¬ m.v 34 ≤ m.v 10 → False := neg_trans

theorem c12822 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 12 → ¬ m.v 34 ≤ m.v 12 → False := neg_trans

theorem c12823 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 17 → ¬ m.v 34 ≤ m.v 17 → False := neg_trans

theorem c12827 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c12828 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 26 → ¬ m.v 34 ≤ m.v 26 → False := neg_trans

theorem c12834 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 74 → ¬ m.v 34 ≤ m.v 74 → False := neg_trans

theorem c12840 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c12841 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 34 ≤ m.v 139 → False := neg_trans

theorem c12842 (m : Model) : m.v 34 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c12847 (m : Model) : m.v 34 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 34 ≤ m.v 11 → False := neg_trans

theorem c12848 (m : Model) : m.v 34 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 34 ≤ m.v 12 → False := neg_trans

theorem c12849 (m : Model) : m.v 34 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans

theorem c12852 (m : Model) : m.v 34 ≤ m.v 17 → m.v 17 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c12867 (m : Model) : m.v 34 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c12868 (m : Model) : m.v 34 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c12882 (m : Model) : m.v 34 ≤ m.v 18 → m.v 18 ≤ m.v 41 → ¬ m.v 34 ≤ m.v 41 → False := neg_trans

theorem c12887 (m : Model) : m.v 34 ≤ m.v 18 → m.v 18 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c12894 (m : Model) : m.v 34 ≤ m.v 18 → m.v 18 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c12895 (m : Model) : m.v 34 ≤ m.v 18 → m.v 18 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c12900 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans

theorem c12903 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c12904 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c12905 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 26 → ¬ m.v 34 ≤ m.v 26 → False := neg_trans

theorem c12906 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c12907 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c12910 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 34 ≤ m.v 69 → False := neg_trans

theorem c12913 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 34 ≤ m.v 123 → False := neg_trans

theorem c12914 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 34 ≤ m.v 125 → False := neg_trans

theorem c12916 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c12918 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c12920 (m : Model) : m.v 34 ≤ m.v 19 → m.v 19 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c12922 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 10 → ¬ m.v 34 ≤ m.v 10 → False := neg_trans

theorem c12926 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 17 → ¬ m.v 34 ≤ m.v 17 → False := neg_trans

theorem c12929 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c12930 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 26 → ¬ m.v 34 ≤ m.v 26 → False := neg_trans

theorem c12937 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c12938 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c12939 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 34 ≤ m.v 123 → False := neg_trans

theorem c12941 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 131 → ¬ m.v 34 ≤ m.v 131 → False := neg_trans

theorem c12944 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c12946 (m : Model) : m.v 34 ≤ m.v 20 → m.v 20 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c12972 (m : Model) : m.v 34 ≤ m.v 25 → m.v 25 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c12977 (m : Model) : m.v 34 ≤ m.v 26 → m.v 26 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans

theorem c12979 (m : Model) : m.v 34 ≤ m.v 26 → m.v 26 ≤ m.v 18 → ¬ m.v 34 ≤ m.v 18 → False := neg_trans

theorem c12980 (m : Model) : m.v 34 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 34 ≤ m.v 19 → False := neg_trans

theorem c12983 (m : Model) : m.v 34 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c12997 (m : Model) : m.v 34 ≤ m.v 26 → m.v 26 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c13009 (m : Model) : m.v 34 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13012 (m : Model) : m.v 34 ≤ m.v 27 → m.v 27 ≤ m.v 74 → ¬ m.v 34 ≤ m.v 74 → False := neg_trans

theorem c13016 (m : Model) : m.v 34 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 34 ≤ m.v 123 → False := neg_trans

theorem c13023 (m : Model) : m.v 34 ≤ m.v 27 → m.v 27 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c13030 (m : Model) : m.v 34 ≤ m.v 33 → m.v 33 ≤ m.v 18 → ¬ m.v 34 ≤ m.v 18 → False := neg_trans

theorem c13031 (m : Model) : m.v 34 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 34 ≤ m.v 19 → False := neg_trans

theorem c13034 (m : Model) : m.v 34 ≤ m.v 33 → m.v 33 ≤ m.v 26 → ¬ m.v 34 ≤ m.v 26 → False := neg_trans

theorem c13035 (m : Model) : m.v 34 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13038 (m : Model) : m.v 34 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 34 ≤ m.v 74 → False := neg_trans

theorem c13050 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 9 → ¬ m.v 34 ≤ m.v 9 → False := neg_trans

theorem c13051 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 10 → ¬ m.v 34 ≤ m.v 10 → False := neg_trans

theorem c13052 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 11 → ¬ m.v 34 ≤ m.v 11 → False := neg_trans

theorem c13053 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 12 → ¬ m.v 34 ≤ m.v 12 → False := neg_trans

theorem c13055 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 34 ≤ m.v 17 → False := neg_trans

theorem c13056 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 34 ≤ m.v 18 → False := neg_trans

theorem c13058 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13059 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c13063 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 34 ≤ m.v 69 → False := neg_trans

theorem c13064 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 76 → ¬ m.v 34 ≤ m.v 76 → False := neg_trans

theorem c13066 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13067 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13068 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 34 ≤ m.v 125 → False := neg_trans

theorem c13069 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 34 ≤ m.v 131 → False := neg_trans

theorem c13070 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13071 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 34 ≤ m.v 139 → False := neg_trans

theorem c13072 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c13073 (m : Model) : m.v 34 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c13082 (m : Model) : m.v 34 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 34 ≤ m.v 18 → False := neg_trans

theorem c13083 (m : Model) : m.v 34 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 34 ≤ m.v 19 → False := neg_trans

theorem c13085 (m : Model) : m.v 34 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c13086 (m : Model) : m.v 34 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13092 (m : Model) : m.v 34 ≤ m.v 67 → m.v 67 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13096 (m : Model) : m.v 34 ≤ m.v 67 → m.v 67 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13109 (m : Model) : m.v 34 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13110 (m : Model) : m.v 34 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13112 (m : Model) : m.v 34 ≤ m.v 69 → m.v 69 ≤ m.v 67 → ¬ m.v 34 ≤ m.v 67 → False := neg_trans

theorem c13116 (m : Model) : m.v 34 ≤ m.v 69 → m.v 69 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13117 (m : Model) : m.v 34 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13121 (m : Model) : m.v 34 ≤ m.v 69 → m.v 69 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13132 (m : Model) : m.v 34 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 34 ≤ m.v 18 → False := neg_trans

theorem c13133 (m : Model) : m.v 34 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c13135 (m : Model) : m.v 34 ≤ m.v 74 → m.v 74 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13136 (m : Model) : m.v 34 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13142 (m : Model) : m.v 34 ≤ m.v 74 → m.v 74 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13146 (m : Model) : m.v 34 ≤ m.v 74 → m.v 74 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13150 (m : Model) : m.v 34 ≤ m.v 74 → m.v 74 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c13157 (m : Model) : m.v 34 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13160 (m : Model) : m.v 34 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13164 (m : Model) : m.v 34 ≤ m.v 76 → m.v 76 ≤ m.v 74 → ¬ m.v 34 ≤ m.v 74 → False := neg_trans

theorem c13166 (m : Model) : m.v 34 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13167 (m : Model) : m.v 34 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13169 (m : Model) : m.v 34 ≤ m.v 76 → m.v 76 ≤ m.v 125 → ¬ m.v 34 ≤ m.v 125 → False := neg_trans

theorem c13185 (m : Model) : m.v 34 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13191 (m : Model) : m.v 34 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13201 (m : Model) : m.v 34 ≤ m.v 83 → m.v 83 ≤ m.v 9 → ¬ m.v 34 ≤ m.v 9 → False := neg_trans

theorem c13207 (m : Model) : m.v 34 ≤ m.v 83 → m.v 83 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13208 (m : Model) : m.v 34 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c13209 (m : Model) : m.v 34 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13222 (m : Model) : m.v 34 ≤ m.v 83 → m.v 83 ≤ m.v 139 → ¬ m.v 34 ≤ m.v 139 → False := neg_trans

theorem c13223 (m : Model) : m.v 34 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c13233 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13235 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13236 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13238 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 34 ≤ m.v 67 → False := neg_trans

theorem c13239 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 69 → ¬ m.v 34 ≤ m.v 69 → False := neg_trans

theorem c13245 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 34 ≤ m.v 131 → False := neg_trans

theorem c13246 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13248 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c13249 (m : Model) : m.v 34 ≤ m.v 90 → m.v 90 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c13258 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13259 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c13261 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13262 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13263 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 67 → ¬ m.v 34 ≤ m.v 67 → False := neg_trans

theorem c13265 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 74 → ¬ m.v 34 ≤ m.v 74 → False := neg_trans

theorem c13266 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 76 → ¬ m.v 34 ≤ m.v 76 → False := neg_trans

theorem c13268 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13271 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13274 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c13276 (m : Model) : m.v 34 ≤ m.v 123 → m.v 123 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c13283 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13286 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13287 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 41 → ¬ m.v 34 ≤ m.v 41 → False := neg_trans

theorem c13291 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 34 ≤ m.v 76 → False := neg_trans

theorem c13292 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13295 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 131 → ¬ m.v 34 ≤ m.v 131 → False := neg_trans

theorem c13296 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13298 (m : Model) : m.v 34 ≤ m.v 125 → m.v 125 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c13304 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 12 → ¬ m.v 34 ≤ m.v 12 → False := neg_trans

theorem c13305 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 17 → ¬ m.v 34 ≤ m.v 17 → False := neg_trans

theorem c13308 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 20 → ¬ m.v 34 ≤ m.v 20 → False := neg_trans

theorem c13311 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13314 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 69 → ¬ m.v 34 ≤ m.v 69 → False := neg_trans

theorem c13316 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 82 → ¬ m.v 34 ≤ m.v 82 → False := neg_trans

theorem c13317 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13318 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13323 (m : Model) : m.v 34 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 34 ≤ m.v 180 → False := neg_trans

theorem c13330 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 34 ≤ m.v 17 → False := neg_trans

theorem c13332 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 19 → ¬ m.v 34 ≤ m.v 19 → False := neg_trans

theorem c13334 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c13335 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13336 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13343 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13344 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13348 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 34 ≤ m.v 139 → False := neg_trans

theorem c13351 (m : Model) : m.v 34 ≤ m.v 132 → m.v 132 ≤ m.v 188 → ¬ m.v 34 ≤ m.v 188 → False := neg_trans

theorem c13355 (m : Model) : m.v 34 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans

theorem c13362 (m : Model) : m.v 34 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13363 (m : Model) : m.v 34 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 34 ≤ m.v 41 → False := neg_trans

theorem c13368 (m : Model) : m.v 34 ≤ m.v 139 → m.v 139 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13375 (m : Model) : m.v 34 ≤ m.v 139 → m.v 139 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c13377 (m : Model) : m.v 34 ≤ m.v 139 → m.v 139 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c13379 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 34 ≤ m.v 11 → False := neg_trans

theorem c13380 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 34 ≤ m.v 12 → False := neg_trans

theorem c13381 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 34 ≤ m.v 17 → False := neg_trans

theorem c13382 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 34 ≤ m.v 18 → False := neg_trans

theorem c13383 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 34 ≤ m.v 19 → False := neg_trans

theorem c13384 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 25 → ¬ m.v 34 ≤ m.v 25 → False := neg_trans

theorem c13386 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13387 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13391 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 34 ≤ m.v 76 → False := neg_trans

theorem c13393 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 34 ≤ m.v 83 → False := neg_trans

theorem c13394 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13396 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 34 ≤ m.v 125 → False := neg_trans

theorem c13398 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 132 → ¬ m.v 34 ≤ m.v 132 → False := neg_trans

theorem c13399 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 139 → ¬ m.v 34 ≤ m.v 139 → False := neg_trans

theorem c13400 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 34 ≤ m.v 181 → False := neg_trans

theorem c13402 (m : Model) : m.v 34 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c13404 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 34 ≤ m.v 11 → False := neg_trans

theorem c13405 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans

theorem c13406 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 34 ≤ m.v 17 → False := neg_trans

theorem c13410 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 26 → ¬ m.v 34 ≤ m.v 26 → False := neg_trans

theorem c13412 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13415 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 69 → ¬ m.v 34 ≤ m.v 69 → False := neg_trans

theorem c13420 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 34 ≤ m.v 90 → False := neg_trans

theorem c13425 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 34 ≤ m.v 139 → False := neg_trans

theorem c13427 (m : Model) : m.v 34 ≤ m.v 181 → m.v 181 ≤ m.v 188 → ¬ m.v 34 ≤ m.v 188 → False := neg_trans

theorem c13430 (m : Model) : m.v 34 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 34 ≤ m.v 12 → False := neg_trans

theorem c13431 (m : Model) : m.v 34 ≤ m.v 188 → m.v 188 ≤ m.v 13 → ¬ m.v 34 ≤ m.v 13 → False := neg_trans

theorem c13438 (m : Model) : m.v 34 ≤ m.v 188 → m.v 188 ≤ m.v 33 → ¬ m.v 34 ≤ m.v 33 → False := neg_trans

theorem c13439 (m : Model) : m.v 34 ≤ m.v 188 → m.v 188 ≤ m.v 41 → ¬ m.v 34 ≤ m.v 41 → False := neg_trans

theorem c13453 (m : Model) : m.v 34 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 34 ≤ m.v 237 → False := neg_trans

theorem c13461 (m : Model) : m.v 34 ≤ m.v 237 → m.v 237 ≤ m.v 26 → ¬ m.v 34 ≤ m.v 26 → False := neg_trans

theorem c13462 (m : Model) : m.v 34 ≤ m.v 237 → m.v 237 ≤ m.v 27 → ¬ m.v 34 ≤ m.v 27 → False := neg_trans

theorem c13491 (m : Model) : m.v 41 ≤ m.v 9 → m.v 9 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13497 (m : Model) : m.v 41 ≤ m.v 9 → m.v 9 ≤ m.v 82 → ¬ m.v 41 ≤ m.v 82 → False := neg_trans

theorem c13499 (m : Model) : m.v 41 ≤ m.v 9 → m.v 9 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13501 (m : Model) : m.v 41 ≤ m.v 9 → m.v 9 ≤ m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_trans

theorem c13502 (m : Model) : m.v 41 ≤ m.v 9 → m.v 9 ≤ m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_trans

theorem c13503 (m : Model) : m.v 41 ≤ m.v 9 → m.v 9 ≤ m.v 132 → ¬ m.v 41 ≤ m.v 132 → False := neg_trans

theorem c13504 (m : Model) : m.v 41 ≤ m.v 9 → m.v 9 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c13517 (m : Model) : m.v 41 ≤ m.v 10 → m.v 10 ≤ m.v 34 → ¬ m.v 41 ≤ m.v 34 → False := neg_trans

theorem c13522 (m : Model) : m.v 41 ≤ m.v 10 → m.v 10 ≤ m.v 82 → ¬ m.v 41 ≤ m.v 82 → False := neg_trans

theorem c13523 (m : Model) : m.v 41 ≤ m.v 10 → m.v 10 ≤ m.v 83 → ¬ m.v 41 ≤ m.v 83 → False := neg_trans

theorem c13524 (m : Model) : m.v 41 ≤ m.v 10 → m.v 10 ≤ m.v 90 → ¬ m.v 41 ≤ m.v 90 → False := neg_trans

theorem c13527 (m : Model) : m.v 41 ≤ m.v 10 → m.v 10 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c13528 (m : Model) : m.v 41 ≤ m.v 10 → m.v 10 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c13529 (m : Model) : m.v 41 ≤ m.v 10 → m.v 10 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13533 (m : Model) : m.v 41 ≤ m.v 11 → m.v 11 ≤ m.v 13 → ¬ m.v 41 ≤ m.v 13 → False := neg_trans

theorem c13534 (m : Model) : m.v 41 ≤ m.v 11 → m.v 11 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c13551 (m : Model) : m.v 41 ≤ m.v 11 → m.v 11 ≤ m.v 132 → ¬ m.v 41 ≤ m.v 132 → False := neg_trans

theorem c13553 (m : Model) : m.v 41 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans

theorem c13555 (m : Model) : m.v 41 ≤ m.v 12 → m.v 12 ≤ m.v 9 → ¬ m.v 41 ≤ m.v 9 → False := neg_trans

theorem c13556 (m : Model) : m.v 41 ≤ m.v 12 → m.v 12 ≤ m.v 10 → ¬ m.v 41 ≤ m.v 10 → False := neg_trans

theorem c13560 (m : Model) : m.v 41 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c13576 (m : Model) : m.v 41 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 41 ≤ m.v 131 → False := neg_trans

theorem c13577 (m : Model) : m.v 41 ≤ m.v 12 → m.v 12 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c13578 (m : Model) : m.v 41 ≤ m.v 12 → m.v 12 ≤ m.v 180 → ¬ m.v 41 ≤ m.v 180 → False := neg_trans

theorem c13579 (m : Model) : m.v 41 ≤ m.v 12 → m.v 12 ≤ m.v 188 → ¬ m.v 41 ≤ m.v 188 → False := neg_trans

theorem c13581 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 9 → ¬ m.v 41 ≤ m.v 9 → False := neg_trans

theorem c13583 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 11 → ¬ m.v 41 ≤ m.v 11 → False := neg_trans

theorem c13585 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 17 → ¬ m.v 41 ≤ m.v 17 → False := neg_trans

theorem c13586 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 18 → ¬ m.v 41 ≤ m.v 18 → False := neg_trans

theorem c13587 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 41 ≤ m.v 19 → False := neg_trans

theorem c13592 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 33 → ¬ m.v 41 ≤ m.v 33 → False := neg_trans

theorem c13596 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 75 → ¬ m.v 41 ≤ m.v 75 → False := neg_trans

theorem c13598 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 82 → ¬ m.v 41 ≤ m.v 82 → False := neg_trans

theorem c13601 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 125 → ¬ m.v 41 ≤ m.v 125 → False := neg_trans

theorem c13602 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 132 → ¬ m.v 41 ≤ m.v 132 → False := neg_trans

theorem c13603 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 139 → ¬ m.v 41 ≤ m.v 139 → False := neg_trans

theorem c13604 (m : Model) : m.v 41 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 41 ≤ m.v 181 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
