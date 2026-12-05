import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c24455 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24456 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24457 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 131 ≤ m.v 20 → False := neg_trans

theorem c24459 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 131 ≤ m.v 26 → False := neg_trans

theorem c24460 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24466 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 131 ≤ m.v 83 → False := neg_trans

theorem c24509 (m : Model) : m.v 131 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 131 ≤ m.v 26 → False := neg_trans

theorem c24512 (m : Model) : m.v 131 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 131 ≤ m.v 66 → False := neg_trans

theorem c24514 (m : Model) : m.v 131 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 131 ≤ m.v 69 → False := neg_trans

theorem c24519 (m : Model) : m.v 131 ≤ m.v 68 → m.v 68 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24520 (m : Model) : m.v 131 ≤ m.v 68 → m.v 68 ≤ m.v 123 → ¬ m.v 131 ≤ m.v 123 → False := neg_trans

theorem c24521 (m : Model) : m.v 131 ≤ m.v 68 → m.v 68 ≤ m.v 124 → ¬ m.v 131 ≤ m.v 124 → False := neg_trans

theorem c24530 (m : Model) : m.v 131 ≤ m.v 69 → m.v 69 ≤ m.v 12 → ¬ m.v 131 ≤ m.v 12 → False := neg_trans

theorem c24532 (m : Model) : m.v 131 ≤ m.v 69 → m.v 69 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24533 (m : Model) : m.v 131 ≤ m.v 69 → m.v 69 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24541 (m : Model) : m.v 131 ≤ m.v 69 → m.v 69 ≤ m.v 75 → ¬ m.v 131 ≤ m.v 75 → False := neg_trans

theorem c24542 (m : Model) : m.v 131 ≤ m.v 69 → m.v 69 ≤ m.v 82 → ¬ m.v 131 ≤ m.v 82 → False := neg_trans

theorem c24545 (m : Model) : m.v 131 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 131 ≤ m.v 123 → False := neg_trans

theorem c24546 (m : Model) : m.v 131 ≤ m.v 69 → m.v 69 ≤ m.v 124 → ¬ m.v 131 ≤ m.v 124 → False := neg_trans

theorem c24557 (m : Model) : m.v 131 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24560 (m : Model) : m.v 131 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24567 (m : Model) : m.v 131 ≤ m.v 74 → m.v 74 ≤ m.v 82 → ¬ m.v 131 ≤ m.v 82 → False := neg_trans

theorem c24572 (m : Model) : m.v 131 ≤ m.v 74 → m.v 74 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24582 (m : Model) : m.v 131 ≤ m.v 75 → m.v 75 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24585 (m : Model) : m.v 131 ≤ m.v 75 → m.v 75 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24592 (m : Model) : m.v 131 ≤ m.v 75 → m.v 75 ≤ m.v 82 → ¬ m.v 131 ≤ m.v 82 → False := neg_trans

theorem c24594 (m : Model) : m.v 131 ≤ m.v 75 → m.v 75 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24597 (m : Model) : m.v 131 ≤ m.v 75 → m.v 75 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24600 (m : Model) : m.v 131 ≤ m.v 75 → m.v 75 ≤ m.v 181 → ¬ m.v 131 ≤ m.v 181 → False := neg_trans

theorem c24602 (m : Model) : m.v 131 ≤ m.v 75 → m.v 75 ≤ m.v 237 → ¬ m.v 131 ≤ m.v 237 → False := neg_trans

theorem c24611 (m : Model) : m.v 131 ≤ m.v 82 → m.v 82 ≤ m.v 34 → ¬ m.v 131 ≤ m.v 34 → False := neg_trans

theorem c24618 (m : Model) : m.v 131 ≤ m.v 82 → m.v 82 ≤ m.v 75 → ¬ m.v 131 ≤ m.v 75 → False := neg_trans

theorem c24619 (m : Model) : m.v 131 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 131 ≤ m.v 83 → False := neg_trans

theorem c24626 (m : Model) : m.v 131 ≤ m.v 82 → m.v 82 ≤ m.v 181 → ¬ m.v 131 ≤ m.v 181 → False := neg_trans

theorem c24635 (m : Model) : m.v 131 ≤ m.v 83 → m.v 83 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24636 (m : Model) : m.v 131 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 131 ≤ m.v 34 → False := neg_trans

theorem c24638 (m : Model) : m.v 131 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 131 ≤ m.v 66 → False := neg_trans

theorem c24645 (m : Model) : m.v 131 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24646 (m : Model) : m.v 131 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 131 ≤ m.v 123 → False := neg_trans

theorem c24647 (m : Model) : m.v 131 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24662 (m : Model) : m.v 131 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24664 (m : Model) : m.v 131 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24671 (m : Model) : m.v 131 ≤ m.v 90 → m.v 90 ≤ m.v 124 → ¬ m.v 131 ≤ m.v 124 → False := neg_trans

theorem c24672 (m : Model) : m.v 131 ≤ m.v 90 → m.v 90 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24733 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24734 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24737 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 26 → ¬ m.v 131 ≤ m.v 26 → False := neg_trans

theorem c24738 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 131 ≤ m.v 34 → False := neg_trans

theorem c24741 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24742 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24743 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 69 → ¬ m.v 131 ≤ m.v 69 → False := neg_trans

theorem c24744 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 131 ≤ m.v 74 → False := neg_trans

theorem c24745 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 131 ≤ m.v 75 → False := neg_trans

theorem c24746 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 131 ≤ m.v 83 → False := neg_trans

theorem c24747 (m : Model) : m.v 131 ≤ m.v 125 → m.v 125 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24758 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 131 ≤ m.v 17 → False := neg_trans

theorem c24760 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24763 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24765 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24768 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24771 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 82 → ¬ m.v 131 ≤ m.v 82 → False := neg_trans

theorem c24773 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24778 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 131 ≤ m.v 180 → False := neg_trans

theorem c24779 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 181 → ¬ m.v 131 ≤ m.v 181 → False := neg_trans

theorem c24780 (m : Model) : m.v 131 ≤ m.v 132 → m.v 132 ≤ m.v 188 → ¬ m.v 131 ≤ m.v 188 → False := neg_trans

theorem c24785 (m : Model) : m.v 131 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24789 (m : Model) : m.v 131 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24791 (m : Model) : m.v 131 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24793 (m : Model) : m.v 131 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24796 (m : Model) : m.v 131 ≤ m.v 139 → m.v 139 ≤ m.v 75 → ¬ m.v 131 ≤ m.v 75 → False := neg_trans

theorem c24797 (m : Model) : m.v 131 ≤ m.v 139 → m.v 139 ≤ m.v 82 → ¬ m.v 131 ≤ m.v 82 → False := neg_trans

theorem c24806 (m : Model) : m.v 131 ≤ m.v 139 → m.v 139 ≤ m.v 188 → ¬ m.v 131 ≤ m.v 188 → False := neg_trans

theorem c24808 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 11 → ¬ m.v 131 ≤ m.v 11 → False := neg_trans

theorem c24809 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 12 → ¬ m.v 131 ≤ m.v 12 → False := neg_trans

theorem c24810 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 17 → ¬ m.v 131 ≤ m.v 17 → False := neg_trans

theorem c24811 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24812 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24816 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 131 ≤ m.v 34 → False := neg_trans

theorem c24817 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24819 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24820 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24824 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 131 ≤ m.v 83 → False := neg_trans

theorem c24825 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24828 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24831 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 131 ≤ m.v 181 → False := neg_trans

theorem c24832 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 188 → ¬ m.v 131 ≤ m.v 188 → False := neg_trans

theorem c24833 (m : Model) : m.v 131 ≤ m.v 180 → m.v 180 ≤ m.v 237 → ¬ m.v 131 ≤ m.v 237 → False := neg_trans

theorem c24835 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 131 ≤ m.v 17 → False := neg_trans

theorem c24836 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24837 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 131 ≤ m.v 20 → False := neg_trans

theorem c24839 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 26 → ¬ m.v 131 ≤ m.v 26 → False := neg_trans

theorem c24842 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24843 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 131 ≤ m.v 66 → False := neg_trans

theorem c24844 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24850 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24858 (m : Model) : m.v 131 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 131 ≤ m.v 237 → False := neg_trans

theorem c24861 (m : Model) : m.v 131 ≤ m.v 188 → m.v 188 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24867 (m : Model) : m.v 131 ≤ m.v 188 → m.v 188 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24869 (m : Model) : m.v 131 ≤ m.v 188 → m.v 188 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24883 (m : Model) : m.v 131 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 131 ≤ m.v 237 → False := neg_trans

theorem c24886 (m : Model) : m.v 131 ≤ m.v 237 → m.v 237 ≤ m.v 18 → ¬ m.v 131 ≤ m.v 18 → False := neg_trans

theorem c24887 (m : Model) : m.v 131 ≤ m.v 237 → m.v 237 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24894 (m : Model) : m.v 131 ≤ m.v 237 → m.v 237 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24895 (m : Model) : m.v 131 ≤ m.v 237 → m.v 237 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24958 (m : Model) : m.v 132 ≤ m.v 11 → m.v 11 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c24972 (m : Model) : m.v 132 ≤ m.v 13 → m.v 13 ≤ m.v 67 → ¬ m.v 132 ≤ m.v 67 → False := neg_trans

theorem c24982 (m : Model) : m.v 132 ≤ m.v 13 → m.v 13 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c24986 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 132 ≤ m.v 11 → False := neg_trans

theorem c24987 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 13 → ¬ m.v 132 ≤ m.v 13 → False := neg_trans

theorem c24990 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c24994 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c24995 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 132 ≤ m.v 41 → False := neg_trans

theorem c25005 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 131 → ¬ m.v 132 ≤ m.v 131 → False := neg_trans

theorem c25007 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_trans

theorem c25008 (m : Model) : m.v 132 ≤ m.v 17 → m.v 17 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25034 (m : Model) : m.v 132 ≤ m.v 18 → m.v 18 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25041 (m : Model) : m.v 132 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25045 (m : Model) : m.v 132 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25050 (m : Model) : m.v 132 ≤ m.v 19 → m.v 19 ≤ m.v 69 → ¬ m.v 132 ≤ m.v 69 → False := neg_trans

theorem c25053 (m : Model) : m.v 132 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 132 ≤ m.v 123 → False := neg_trans

theorem c25055 (m : Model) : m.v 132 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25056 (m : Model) : m.v 132 ≤ m.v 19 → m.v 19 ≤ m.v 131 → ¬ m.v 132 ≤ m.v 131 → False := neg_trans

theorem c25063 (m : Model) : m.v 132 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 132 ≤ m.v 13 → False := neg_trans

theorem c25064 (m : Model) : m.v 132 ≤ m.v 20 → m.v 20 ≤ m.v 17 → ¬ m.v 132 ≤ m.v 17 → False := neg_trans

theorem c25066 (m : Model) : m.v 132 ≤ m.v 20 → m.v 20 ≤ m.v 19 → ¬ m.v 132 ≤ m.v 19 → False := neg_trans

theorem c25084 (m : Model) : m.v 132 ≤ m.v 20 → m.v 20 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25090 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 17 → ¬ m.v 132 ≤ m.v 17 → False := neg_trans

theorem c25091 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 132 ≤ m.v 18 → False := neg_trans

theorem c25093 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25094 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25095 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25096 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25101 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 76 → ¬ m.v 132 ≤ m.v 76 → False := neg_trans

theorem c25102 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 132 ≤ m.v 82 → False := neg_trans

theorem c25103 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25106 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25107 (m : Model) : m.v 132 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 132 ≤ m.v 131 → False := neg_trans

theorem c25115 (m : Model) : m.v 132 ≤ m.v 27 → m.v 27 ≤ m.v 17 → ¬ m.v 132 ≤ m.v 17 → False := neg_trans

theorem c25118 (m : Model) : m.v 132 ≤ m.v 27 → m.v 27 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25120 (m : Model) : m.v 132 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25121 (m : Model) : m.v 132 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25127 (m : Model) : m.v 132 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25145 (m : Model) : m.v 132 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25146 (m : Model) : m.v 132 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25149 (m : Model) : m.v 132 ≤ m.v 33 → m.v 33 ≤ m.v 68 → ¬ m.v 132 ≤ m.v 68 → False := neg_trans

theorem c25152 (m : Model) : m.v 132 ≤ m.v 33 → m.v 33 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25154 (m : Model) : m.v 132 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 132 ≤ m.v 123 → False := neg_trans

theorem c25158 (m : Model) : m.v 132 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_trans

theorem c25159 (m : Model) : m.v 132 ≤ m.v 33 → m.v 33 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25163 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 11 → ¬ m.v 132 ≤ m.v 11 → False := neg_trans

theorem c25164 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 132 ≤ m.v 13 → False := neg_trans

theorem c25172 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 132 ≤ m.v 41 → False := neg_trans

theorem c25174 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 69 → ¬ m.v 132 ≤ m.v 69 → False := neg_trans

theorem c25179 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 90 → ¬ m.v 132 ≤ m.v 90 → False := neg_trans

theorem c25180 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 132 ≤ m.v 123 → False := neg_trans

theorem c25181 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25184 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_trans

theorem c25185 (m : Model) : m.v 132 ≤ m.v 34 → m.v 34 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25191 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 132 ≤ m.v 17 → False := neg_trans

theorem c25192 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 132 ≤ m.v 18 → False := neg_trans

theorem c25203 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25204 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 132 ≤ m.v 90 → False := neg_trans

theorem c25205 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 132 ≤ m.v 124 → False := neg_trans

theorem c25206 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25207 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 132 ≤ m.v 131 → False := neg_trans

theorem c25209 (m : Model) : m.v 132 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_trans

theorem c25215 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 132 ≤ m.v 13 → False := neg_trans

theorem c25216 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 132 ≤ m.v 17 → False := neg_trans

theorem c25217 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 132 ≤ m.v 18 → False := neg_trans

theorem c25218 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 132 ≤ m.v 19 → False := neg_trans

theorem c25219 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25221 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25227 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 82 → ¬ m.v 132 ≤ m.v 82 → False := neg_trans

theorem c25228 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25233 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 132 ≤ m.v 131 → False := neg_trans

theorem c25235 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_trans

theorem c25236 (m : Model) : m.v 132 ≤ m.v 66 → m.v 66 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25246 (m : Model) : m.v 132 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25262 (m : Model) : m.v 132 ≤ m.v 67 → m.v 67 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25270 (m : Model) : m.v 132 ≤ m.v 68 → m.v 68 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25271 (m : Model) : m.v 132 ≤ m.v 68 → m.v 68 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25275 (m : Model) : m.v 132 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 132 ≤ m.v 69 → False := neg_trans

theorem c25277 (m : Model) : m.v 132 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 132 ≤ m.v 76 → False := neg_trans

theorem c25279 (m : Model) : m.v 132 ≤ m.v 68 → m.v 68 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25283 (m : Model) : m.v 132 ≤ m.v 68 → m.v 68 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25296 (m : Model) : m.v 132 ≤ m.v 69 → m.v 69 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25299 (m : Model) : m.v 132 ≤ m.v 69 → m.v 69 ≤ m.v 66 → ¬ m.v 132 ≤ m.v 66 → False := neg_trans

theorem c25307 (m : Model) : m.v 132 ≤ m.v 69 → m.v 69 ≤ m.v 123 → ¬ m.v 132 ≤ m.v 123 → False := neg_trans

theorem c25312 (m : Model) : m.v 132 ≤ m.v 69 → m.v 69 ≤ m.v 181 → ¬ m.v 132 ≤ m.v 181 → False := neg_trans

theorem c25319 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 132 ≤ m.v 18 → False := neg_trans

theorem c25321 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25322 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25323 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25325 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 67 → ¬ m.v 132 ≤ m.v 67 → False := neg_trans

theorem c25326 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 68 → ¬ m.v 132 ≤ m.v 68 → False := neg_trans

theorem c25329 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 82 → ¬ m.v 132 ≤ m.v 82 → False := neg_trans

theorem c25330 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25331 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 90 → ¬ m.v 132 ≤ m.v 90 → False := neg_trans

theorem c25334 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25335 (m : Model) : m.v 132 ≤ m.v 74 → m.v 74 ≤ m.v 131 → ¬ m.v 132 ≤ m.v 131 → False := neg_trans

theorem c25344 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25345 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 132 ≤ m.v 25 → False := neg_trans

theorem c25346 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25347 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25351 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 132 ≤ m.v 68 → False := neg_trans

theorem c25352 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 69 → ¬ m.v 132 ≤ m.v 69 → False := neg_trans

theorem c25354 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 132 ≤ m.v 82 → False := neg_trans

theorem c25355 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25356 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 132 ≤ m.v 90 → False := neg_trans

theorem c25364 (m : Model) : m.v 132 ≤ m.v 76 → m.v 76 ≤ m.v 237 → ¬ m.v 132 ≤ m.v 237 → False := neg_trans

theorem c25371 (m : Model) : m.v 132 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25372 (m : Model) : m.v 132 ≤ m.v 82 → m.v 82 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25376 (m : Model) : m.v 132 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 132 ≤ m.v 68 → False := neg_trans

theorem c25379 (m : Model) : m.v 132 ≤ m.v 82 → m.v 82 ≤ m.v 76 → ¬ m.v 132 ≤ m.v 76 → False := neg_trans

theorem c25380 (m : Model) : m.v 132 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 132 ≤ m.v 83 → False := neg_trans

theorem c25392 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 132 ≤ m.v 13 → False := neg_trans

theorem c25395 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 132 ≤ m.v 25 → False := neg_trans

theorem c25396 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25397 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25398 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25399 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 41 → ¬ m.v 132 ≤ m.v 41 → False := neg_trans

theorem c25405 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 76 → ¬ m.v 132 ≤ m.v 76 → False := neg_trans

theorem c25407 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 132 ≤ m.v 90 → False := neg_trans

theorem c25409 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25412 (m : Model) : m.v 132 ≤ m.v 83 → m.v 83 ≤ m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_trans

theorem c25418 (m : Model) : m.v 132 ≤ m.v 90 → m.v 90 ≤ m.v 13 → ¬ m.v 132 ≤ m.v 13 → False := neg_trans

theorem c25420 (m : Model) : m.v 132 ≤ m.v 90 → m.v 90 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25421 (m : Model) : m.v 132 ≤ m.v 90 → m.v 90 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25423 (m : Model) : m.v 132 ≤ m.v 90 → m.v 90 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans

theorem c25424 (m : Model) : m.v 132 ≤ m.v 90 → m.v 90 ≤ m.v 41 → ¬ m.v 132 ≤ m.v 41 → False := neg_trans

theorem c25434 (m : Model) : m.v 132 ≤ m.v 90 → m.v 90 ≤ m.v 125 → ¬ m.v 132 ≤ m.v 125 → False := neg_trans

theorem c25437 (m : Model) : m.v 132 ≤ m.v 90 → m.v 90 ≤ m.v 180 → ¬ m.v 132 ≤ m.v 180 → False := neg_trans

theorem c25446 (m : Model) : m.v 132 ≤ m.v 123 → m.v 123 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25497 (m : Model) : m.v 132 ≤ m.v 125 → m.v 125 ≤ m.v 20 → ¬ m.v 132 ≤ m.v 20 → False := neg_trans

theorem c25507 (m : Model) : m.v 132 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 132 ≤ m.v 76 → False := neg_trans

theorem c25545 (m : Model) : m.v 132 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 132 ≤ m.v 13 → False := neg_trans

theorem c25547 (m : Model) : m.v 132 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 132 ≤ m.v 18 → False := neg_trans

theorem c25550 (m : Model) : m.v 132 ≤ m.v 139 → m.v 139 ≤ m.v 27 → ¬ m.v 132 ≤ m.v 27 → False := neg_trans

theorem c25551 (m : Model) : m.v 132 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 132 ≤ m.v 33 → False := neg_trans

theorem c25552 (m : Model) : m.v 132 ≤ m.v 139 → m.v 139 ≤ m.v 34 → ¬ m.v 132 ≤ m.v 34 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
