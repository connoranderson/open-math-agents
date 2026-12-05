import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c23487 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 9 → ¬ m.v 125 ≤ m.v 9 → False := neg_trans

theorem c23488 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 10 → ¬ m.v 125 ≤ m.v 10 → False := neg_trans

theorem c23490 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 17 → ¬ m.v 125 ≤ m.v 17 → False := neg_trans

theorem c23491 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23492 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 20 → ¬ m.v 125 ≤ m.v 20 → False := neg_trans

theorem c23495 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 125 ≤ m.v 27 → False := neg_trans

theorem c23505 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23506 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23509 (m : Model) : m.v 125 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c23517 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 125 ≤ m.v 20 → False := neg_trans

theorem c23520 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 125 ≤ m.v 27 → False := neg_trans

theorem c23521 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c23523 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23524 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 125 ≤ m.v 67 → False := neg_trans

theorem c23529 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 123 → ¬ m.v 125 ≤ m.v 123 → False := neg_trans

theorem c23531 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23534 (m : Model) : m.v 125 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c23542 (m : Model) : m.v 125 ≤ m.v 20 → m.v 20 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23546 (m : Model) : m.v 125 ≤ m.v 20 → m.v 20 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c23547 (m : Model) : m.v 125 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c23548 (m : Model) : m.v 125 ≤ m.v 20 → m.v 20 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23556 (m : Model) : m.v 125 ≤ m.v 20 → m.v 20 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23558 (m : Model) : m.v 125 ≤ m.v 20 → m.v 20 ≤ m.v 132 → ¬ m.v 125 ≤ m.v 132 → False := neg_trans

theorem c23566 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 17 → ¬ m.v 125 ≤ m.v 17 → False := neg_trans

theorem c23567 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 18 → ¬ m.v 125 ≤ m.v 18 → False := neg_trans

theorem c23568 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23570 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 125 ≤ m.v 26 → False := neg_trans

theorem c23571 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 27 → ¬ m.v 125 ≤ m.v 27 → False := neg_trans

theorem c23574 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23575 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 125 ≤ m.v 67 → False := neg_trans

theorem c23577 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 75 → ¬ m.v 125 ≤ m.v 75 → False := neg_trans

theorem c23581 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23582 (m : Model) : m.v 125 ≤ m.v 25 → m.v 25 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23593 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23596 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 27 → ¬ m.v 125 ≤ m.v 27 → False := neg_trans

theorem c23597 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c23599 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23600 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 125 ≤ m.v 68 → False := neg_trans

theorem c23605 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 123 → ¬ m.v 125 ≤ m.v 123 → False := neg_trans

theorem c23607 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23609 (m : Model) : m.v 125 ≤ m.v 26 → m.v 26 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c23614 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 10 → ¬ m.v 125 ≤ m.v 10 → False := neg_trans

theorem c23615 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 13 → ¬ m.v 125 ≤ m.v 13 → False := neg_trans

theorem c23617 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 18 → ¬ m.v 125 ≤ m.v 18 → False := neg_trans

theorem c23618 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23623 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c23624 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23625 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 69 → ¬ m.v 125 ≤ m.v 69 → False := neg_trans

theorem c23630 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 90 → ¬ m.v 125 ≤ m.v 90 → False := neg_trans

theorem c23631 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 123 → ¬ m.v 125 ≤ m.v 123 → False := neg_trans

theorem c23632 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23633 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 132 → ¬ m.v 125 ≤ m.v 132 → False := neg_trans

theorem c23634 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 139 → ¬ m.v 125 ≤ m.v 139 → False := neg_trans

theorem c23635 (m : Model) : m.v 125 ≤ m.v 27 → m.v 27 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c23642 (m : Model) : m.v 125 ≤ m.v 34 → m.v 34 ≤ m.v 17 → ¬ m.v 125 ≤ m.v 17 → False := neg_trans

theorem c23649 (m : Model) : m.v 125 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c23656 (m : Model) : m.v 125 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 125 ≤ m.v 123 → False := neg_trans

theorem c23659 (m : Model) : m.v 125 ≤ m.v 34 → m.v 34 ≤ m.v 139 → ¬ m.v 125 ≤ m.v 139 → False := neg_trans

theorem c23665 (m : Model) : m.v 125 ≤ m.v 41 → m.v 41 ≤ m.v 10 → ¬ m.v 125 ≤ m.v 10 → False := neg_trans

theorem c23677 (m : Model) : m.v 125 ≤ m.v 41 → m.v 41 ≤ m.v 75 → ¬ m.v 125 ≤ m.v 75 → False := neg_trans

theorem c23678 (m : Model) : m.v 125 ≤ m.v 41 → m.v 41 ≤ m.v 76 → ¬ m.v 125 ≤ m.v 76 → False := neg_trans

theorem c23680 (m : Model) : m.v 125 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 125 ≤ m.v 90 → False := neg_trans

theorem c23682 (m : Model) : m.v 125 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23686 (m : Model) : m.v 125 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 125 ≤ m.v 181 → False := neg_trans

theorem c23688 (m : Model) : m.v 125 ≤ m.v 41 → m.v 41 ≤ m.v 237 → ¬ m.v 125 ≤ m.v 237 → False := neg_trans

theorem c23690 (m : Model) : m.v 125 ≤ m.v 66 → m.v 66 ≤ m.v 10 → ¬ m.v 125 ≤ m.v 10 → False := neg_trans

theorem c23691 (m : Model) : m.v 125 ≤ m.v 66 → m.v 66 ≤ m.v 13 → ¬ m.v 125 ≤ m.v 13 → False := neg_trans

theorem c23696 (m : Model) : m.v 125 ≤ m.v 66 → m.v 66 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c23697 (m : Model) : m.v 125 ≤ m.v 66 → m.v 66 ≤ m.v 26 → ¬ m.v 125 ≤ m.v 26 → False := neg_trans

theorem c23709 (m : Model) : m.v 125 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23719 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 18 → ¬ m.v 125 ≤ m.v 18 → False := neg_trans

theorem c23720 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23721 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 20 → ¬ m.v 125 ≤ m.v 20 → False := neg_trans

theorem c23722 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c23724 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23725 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 125 ≤ m.v 68 → False := neg_trans

theorem c23726 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 69 → ¬ m.v 125 ≤ m.v 69 → False := neg_trans

theorem c23728 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 75 → ¬ m.v 125 ≤ m.v 75 → False := neg_trans

theorem c23729 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 125 ≤ m.v 76 → False := neg_trans

theorem c23730 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 83 → ¬ m.v 125 ≤ m.v 83 → False := neg_trans

theorem c23733 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23734 (m : Model) : m.v 125 ≤ m.v 67 → m.v 67 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23744 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 18 → ¬ m.v 125 ≤ m.v 18 → False := neg_trans

theorem c23745 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23746 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 20 → ¬ m.v 125 ≤ m.v 20 → False := neg_trans

theorem c23747 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 125 ≤ m.v 26 → False := neg_trans

theorem c23749 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23750 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 67 → ¬ m.v 125 ≤ m.v 67 → False := neg_trans

theorem c23751 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 125 ≤ m.v 69 → False := neg_trans

theorem c23754 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 125 ≤ m.v 76 → False := neg_trans

theorem c23755 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 83 → ¬ m.v 125 ≤ m.v 83 → False := neg_trans

theorem c23759 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23762 (m : Model) : m.v 125 ≤ m.v 68 → m.v 68 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c23770 (m : Model) : m.v 125 ≤ m.v 69 → m.v 69 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23773 (m : Model) : m.v 125 ≤ m.v 69 → m.v 69 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c23774 (m : Model) : m.v 125 ≤ m.v 69 → m.v 69 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c23782 (m : Model) : m.v 125 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 125 ≤ m.v 90 → False := neg_trans

theorem c23785 (m : Model) : m.v 125 ≤ m.v 69 → m.v 69 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23795 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 18 → ¬ m.v 125 ≤ m.v 18 → False := neg_trans

theorem c23796 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c23798 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 27 → ¬ m.v 125 ≤ m.v 27 → False := neg_trans

theorem c23801 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 67 → ¬ m.v 125 ≤ m.v 67 → False := neg_trans

theorem c23802 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 68 → ¬ m.v 125 ≤ m.v 68 → False := neg_trans

theorem c23804 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 75 → ¬ m.v 125 ≤ m.v 75 → False := neg_trans

theorem c23805 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 76 → ¬ m.v 125 ≤ m.v 76 → False := neg_trans

theorem c23806 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 83 → ¬ m.v 125 ≤ m.v 83 → False := neg_trans

theorem c23809 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c23810 (m : Model) : m.v 125 ≤ m.v 74 → m.v 74 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23820 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c23821 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c23822 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 26 → ¬ m.v 125 ≤ m.v 26 → False := neg_trans

theorem c23825 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23826 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 67 → ¬ m.v 125 ≤ m.v 67 → False := neg_trans

theorem c23827 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 68 → ¬ m.v 125 ≤ m.v 68 → False := neg_trans

theorem c23830 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 125 ≤ m.v 76 → False := neg_trans

theorem c23835 (m : Model) : m.v 125 ≤ m.v 75 → m.v 75 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23846 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c23847 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 26 → ¬ m.v 125 ≤ m.v 26 → False := neg_trans

theorem c23849 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c23850 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c23852 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 125 ≤ m.v 67 → False := neg_trans

theorem c23853 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 125 ≤ m.v 68 → False := neg_trans

theorem c23857 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 125 ≤ m.v 83 → False := neg_trans

theorem c23858 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 125 ≤ m.v 90 → False := neg_trans

theorem c23861 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 132 → ¬ m.v 125 ≤ m.v 132 → False := neg_trans

theorem c23863 (m : Model) : m.v 125 ≤ m.v 76 → m.v 76 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c23871 (m : Model) : m.v 125 ≤ m.v 83 → m.v 83 ≤ m.v 20 → ¬ m.v 125 ≤ m.v 20 → False := neg_trans

theorem c23872 (m : Model) : m.v 125 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c23874 (m : Model) : m.v 125 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c23883 (m : Model) : m.v 125 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 125 ≤ m.v 90 → False := neg_trans

theorem c23884 (m : Model) : m.v 125 ≤ m.v 83 → m.v 83 ≤ m.v 123 → ¬ m.v 125 ≤ m.v 123 → False := neg_trans

theorem c23885 (m : Model) : m.v 125 ≤ m.v 83 → m.v 83 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23901 (m : Model) : m.v 125 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23910 (m : Model) : m.v 125 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 125 ≤ m.v 131 → False := neg_trans

theorem c23911 (m : Model) : m.v 125 ≤ m.v 90 → m.v 90 ≤ m.v 132 → ¬ m.v 125 ≤ m.v 132 → False := neg_trans

theorem c23927 (m : Model) : m.v 125 ≤ m.v 123 → m.v 123 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c23974 (m : Model) : m.v 125 ≤ m.v 131 → m.v 131 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c23977 (m : Model) : m.v 125 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c23980 (m : Model) : m.v 125 ≤ m.v 131 → m.v 131 ≤ m.v 68 → ¬ m.v 125 ≤ m.v 68 → False := neg_trans

theorem c23982 (m : Model) : m.v 125 ≤ m.v 131 → m.v 131 ≤ m.v 74 → ¬ m.v 125 ≤ m.v 74 → False := neg_trans

theorem c23990 (m : Model) : m.v 125 ≤ m.v 131 → m.v 131 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c23996 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 125 ≤ m.v 17 → False := neg_trans

theorem c23998 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 19 → ¬ m.v 125 ≤ m.v 19 → False := neg_trans

theorem c24000 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 125 ≤ m.v 25 → False := neg_trans

theorem c24001 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 27 → ¬ m.v 125 ≤ m.v 27 → False := neg_trans

theorem c24002 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c24003 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c24005 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 67 → ¬ m.v 125 ≤ m.v 67 → False := neg_trans

theorem c24008 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 125 ≤ m.v 74 → False := neg_trans

theorem c24010 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 125 ≤ m.v 83 → False := neg_trans

theorem c24013 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c24016 (m : Model) : m.v 125 ≤ m.v 132 → m.v 132 ≤ m.v 180 → ¬ m.v 125 ≤ m.v 180 → False := neg_trans

theorem c24022 (m : Model) : m.v 125 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 125 ≤ m.v 17 → False := neg_trans

theorem c24029 (m : Model) : m.v 125 ≤ m.v 139 → m.v 139 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c24030 (m : Model) : m.v 125 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c24053 (m : Model) : m.v 125 ≤ m.v 180 → m.v 180 ≤ m.v 34 → ¬ m.v 125 ≤ m.v 34 → False := neg_trans

theorem c24054 (m : Model) : m.v 125 ≤ m.v 180 → m.v 180 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c24057 (m : Model) : m.v 125 ≤ m.v 180 → m.v 180 ≤ m.v 68 → ¬ m.v 125 ≤ m.v 68 → False := neg_trans

theorem c24060 (m : Model) : m.v 125 ≤ m.v 180 → m.v 180 ≤ m.v 76 → ¬ m.v 125 ≤ m.v 76 → False := neg_trans

theorem c24061 (m : Model) : m.v 125 ≤ m.v 180 → m.v 180 ≤ m.v 83 → ¬ m.v 125 ≤ m.v 83 → False := neg_trans

theorem c24062 (m : Model) : m.v 125 ≤ m.v 180 → m.v 180 ≤ m.v 90 → ¬ m.v 125 ≤ m.v 90 → False := neg_trans

theorem c24068 (m : Model) : m.v 125 ≤ m.v 180 → m.v 180 ≤ m.v 181 → ¬ m.v 125 ≤ m.v 181 → False := neg_trans

theorem c24073 (m : Model) : m.v 125 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 125 ≤ m.v 17 → False := neg_trans

theorem c24074 (m : Model) : m.v 125 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 125 ≤ m.v 18 → False := neg_trans

theorem c24075 (m : Model) : m.v 125 ≤ m.v 181 → m.v 181 ≤ m.v 20 → ¬ m.v 125 ≤ m.v 20 → False := neg_trans

theorem c24080 (m : Model) : m.v 125 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 125 ≤ m.v 41 → False := neg_trans

theorem c24088 (m : Model) : m.v 125 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 125 ≤ m.v 90 → False := neg_trans

theorem c24090 (m : Model) : m.v 125 ≤ m.v 181 → m.v 181 ≤ m.v 124 → ¬ m.v 125 ≤ m.v 124 → False := neg_trans

theorem c24096 (m : Model) : m.v 125 ≤ m.v 181 → m.v 181 ≤ m.v 237 → ¬ m.v 125 ≤ m.v 237 → False := neg_trans

theorem c24099 (m : Model) : m.v 125 ≤ m.v 188 → m.v 188 ≤ m.v 17 → ¬ m.v 125 ≤ m.v 17 → False := neg_trans

theorem c24107 (m : Model) : m.v 125 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 125 ≤ m.v 66 → False := neg_trans

theorem c24109 (m : Model) : m.v 125 ≤ m.v 188 → m.v 188 ≤ m.v 69 → ¬ m.v 125 ≤ m.v 69 → False := neg_trans

theorem c24122 (m : Model) : m.v 125 ≤ m.v 188 → m.v 188 ≤ m.v 237 → ¬ m.v 125 ≤ m.v 237 → False := neg_trans

theorem c24134 (m : Model) : m.v 125 ≤ m.v 237 → m.v 237 ≤ m.v 69 → ¬ m.v 125 ≤ m.v 69 → False := neg_trans

theorem c24135 (m : Model) : m.v 125 ≤ m.v 237 → m.v 237 ≤ m.v 74 → ¬ m.v 125 ≤ m.v 74 → False := neg_trans

theorem c24143 (m : Model) : m.v 125 ≤ m.v 237 → m.v 237 ≤ m.v 132 → ¬ m.v 125 ≤ m.v 132 → False := neg_trans

theorem c24175 (m : Model) : m.v 131 ≤ m.v 11 → m.v 11 ≤ m.v 17 → ¬ m.v 131 ≤ m.v 17 → False := neg_trans

theorem c24184 (m : Model) : m.v 131 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 131 ≤ m.v 66 → False := neg_trans

theorem c24190 (m : Model) : m.v 131 ≤ m.v 11 → m.v 11 ≤ m.v 82 → ¬ m.v 131 ≤ m.v 82 → False := neg_trans

theorem c24200 (m : Model) : m.v 131 ≤ m.v 12 → m.v 12 ≤ m.v 17 → ¬ m.v 131 ≤ m.v 17 → False := neg_trans

theorem c24208 (m : Model) : m.v 131 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24210 (m : Model) : m.v 131 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24212 (m : Model) : m.v 131 ≤ m.v 12 → m.v 12 ≤ m.v 69 → ¬ m.v 131 ≤ m.v 69 → False := neg_trans

theorem c24217 (m : Model) : m.v 131 ≤ m.v 12 → m.v 12 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24224 (m : Model) : m.v 131 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 131 ≤ m.v 11 → False := neg_trans

theorem c24225 (m : Model) : m.v 131 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 131 ≤ m.v 12 → False := neg_trans

theorem c24227 (m : Model) : m.v 131 ≤ m.v 17 → m.v 17 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24231 (m : Model) : m.v 131 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24233 (m : Model) : m.v 131 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24236 (m : Model) : m.v 131 ≤ m.v 17 → m.v 17 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24245 (m : Model) : m.v 131 ≤ m.v 17 → m.v 17 ≤ m.v 180 → ¬ m.v 131 ≤ m.v 180 → False := neg_trans

theorem c24271 (m : Model) : m.v 131 ≤ m.v 18 → m.v 18 ≤ m.v 180 → ¬ m.v 131 ≤ m.v 180 → False := neg_trans

theorem c24277 (m : Model) : m.v 131 ≤ m.v 19 → m.v 19 ≤ m.v 17 → ¬ m.v 131 ≤ m.v 17 → False := neg_trans

theorem c24279 (m : Model) : m.v 131 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 131 ≤ m.v 20 → False := neg_trans

theorem c24286 (m : Model) : m.v 131 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24296 (m : Model) : m.v 131 ≤ m.v 19 → m.v 19 ≤ m.v 139 → ¬ m.v 131 ≤ m.v 139 → False := neg_trans

theorem c24297 (m : Model) : m.v 131 ≤ m.v 19 → m.v 19 ≤ m.v 180 → ¬ m.v 131 ≤ m.v 180 → False := neg_trans

theorem c24307 (m : Model) : m.v 131 ≤ m.v 20 → m.v 20 ≤ m.v 26 → ¬ m.v 131 ≤ m.v 26 → False := neg_trans

theorem c24308 (m : Model) : m.v 131 ≤ m.v 20 → m.v 20 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24310 (m : Model) : m.v 131 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24312 (m : Model) : m.v 131 ≤ m.v 20 → m.v 20 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24317 (m : Model) : m.v 131 ≤ m.v 20 → m.v 20 ≤ m.v 123 → ¬ m.v 131 ≤ m.v 123 → False := neg_trans

theorem c24318 (m : Model) : m.v 131 ≤ m.v 20 → m.v 20 ≤ m.v 124 → ¬ m.v 131 ≤ m.v 124 → False := neg_trans

theorem c24330 (m : Model) : m.v 131 ≤ m.v 25 → m.v 25 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24332 (m : Model) : m.v 131 ≤ m.v 25 → m.v 25 ≤ m.v 26 → ¬ m.v 131 ≤ m.v 26 → False := neg_trans

theorem c24333 (m : Model) : m.v 131 ≤ m.v 25 → m.v 25 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24337 (m : Model) : m.v 131 ≤ m.v 25 → m.v 25 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24340 (m : Model) : m.v 131 ≤ m.v 25 → m.v 25 ≤ m.v 82 → ¬ m.v 131 ≤ m.v 82 → False := neg_trans

theorem c24344 (m : Model) : m.v 131 ≤ m.v 25 → m.v 25 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24345 (m : Model) : m.v 131 ≤ m.v 25 → m.v 25 ≤ m.v 132 → ¬ m.v 131 ≤ m.v 132 → False := neg_trans

theorem c24355 (m : Model) : m.v 131 ≤ m.v 26 → m.v 26 ≤ m.v 19 → ¬ m.v 131 ≤ m.v 19 → False := neg_trans

theorem c24357 (m : Model) : m.v 131 ≤ m.v 26 → m.v 26 ≤ m.v 25 → ¬ m.v 131 ≤ m.v 25 → False := neg_trans

theorem c24358 (m : Model) : m.v 131 ≤ m.v 26 → m.v 26 ≤ m.v 33 → ¬ m.v 131 ≤ m.v 33 → False := neg_trans

theorem c24362 (m : Model) : m.v 131 ≤ m.v 26 → m.v 26 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24369 (m : Model) : m.v 131 ≤ m.v 26 → m.v 26 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24377 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 12 → ¬ m.v 131 ≤ m.v 12 → False := neg_trans

theorem c24381 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 20 → ¬ m.v 131 ≤ m.v 20 → False := neg_trans

theorem c24383 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 26 → ¬ m.v 131 ≤ m.v 26 → False := neg_trans

theorem c24384 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 131 ≤ m.v 34 → False := neg_trans

theorem c24385 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24386 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24387 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24388 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 131 ≤ m.v 74 → False := neg_trans

theorem c24393 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 131 ≤ m.v 123 → False := neg_trans

theorem c24397 (m : Model) : m.v 131 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 131 ≤ m.v 180 → False := neg_trans

theorem c24411 (m : Model) : m.v 131 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 131 ≤ m.v 41 → False := neg_trans

theorem c24412 (m : Model) : m.v 131 ≤ m.v 34 → m.v 34 ≤ m.v 67 → ¬ m.v 131 ≤ m.v 67 → False := neg_trans

theorem c24416 (m : Model) : m.v 131 ≤ m.v 34 → m.v 34 ≤ m.v 83 → ¬ m.v 131 ≤ m.v 83 → False := neg_trans

theorem c24419 (m : Model) : m.v 131 ≤ m.v 34 → m.v 34 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24422 (m : Model) : m.v 131 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 131 ≤ m.v 180 → False := neg_trans

theorem c24429 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 131 ≤ m.v 17 → False := neg_trans

theorem c24437 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 68 → ¬ m.v 131 ≤ m.v 68 → False := neg_trans

theorem c24438 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 69 → ¬ m.v 131 ≤ m.v 69 → False := neg_trans

theorem c24439 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 75 → ¬ m.v 131 ≤ m.v 75 → False := neg_trans

theorem c24441 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 83 → ¬ m.v 131 ≤ m.v 83 → False := neg_trans

theorem c24442 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 131 ≤ m.v 90 → False := neg_trans

theorem c24443 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 131 ≤ m.v 124 → False := neg_trans

theorem c24444 (m : Model) : m.v 131 ≤ m.v 41 → m.v 41 ≤ m.v 125 → ¬ m.v 131 ≤ m.v 125 → False := neg_trans

theorem c24452 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 131 ≤ m.v 11 → False := neg_trans

theorem c24453 (m : Model) : m.v 131 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 131 ≤ m.v 12 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
