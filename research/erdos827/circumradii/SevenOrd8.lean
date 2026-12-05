import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c2713 (m : Model) : ¬ m.v 75 ≤ m.v 82 → ¬ m.v 82 ≤ m.v 75 → False := neg_total

theorem c2714 (m : Model) : ¬ m.v 75 ≤ m.v 83 → ¬ m.v 83 ≤ m.v 75 → False := neg_total

theorem c2715 (m : Model) : ¬ m.v 75 ≤ m.v 90 → ¬ m.v 90 ≤ m.v 75 → False := neg_total

theorem c2716 (m : Model) : ¬ m.v 75 ≤ m.v 123 → ¬ m.v 123 ≤ m.v 75 → False := neg_total

theorem c2717 (m : Model) : ¬ m.v 75 ≤ m.v 124 → ¬ m.v 124 ≤ m.v 75 → False := neg_total

theorem c2718 (m : Model) : ¬ m.v 75 ≤ m.v 125 → ¬ m.v 125 ≤ m.v 75 → False := neg_total

theorem c2719 (m : Model) : ¬ m.v 75 ≤ m.v 131 → ¬ m.v 131 ≤ m.v 75 → False := neg_total

theorem c2721 (m : Model) : ¬ m.v 75 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 75 → False := neg_total

theorem c2723 (m : Model) : ¬ m.v 75 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 75 → False := neg_total

theorem c2725 (m : Model) : ¬ m.v 76 ≤ m.v 82 → ¬ m.v 82 ≤ m.v 76 → False := neg_total

theorem c2726 (m : Model) : ¬ m.v 76 ≤ m.v 83 → ¬ m.v 83 ≤ m.v 76 → False := neg_total

theorem c2727 (m : Model) : ¬ m.v 76 ≤ m.v 90 → ¬ m.v 90 ≤ m.v 76 → False := neg_total

theorem c2730 (m : Model) : ¬ m.v 76 ≤ m.v 125 → ¬ m.v 125 ≤ m.v 76 → False := neg_total

theorem c2734 (m : Model) : ¬ m.v 76 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 76 → False := neg_total

theorem c2735 (m : Model) : ¬ m.v 76 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 76 → False := neg_total

theorem c2737 (m : Model) : ¬ m.v 82 ≤ m.v 83 → ¬ m.v 83 ≤ m.v 82 → False := neg_total

theorem c2738 (m : Model) : ¬ m.v 82 ≤ m.v 90 → ¬ m.v 90 ≤ m.v 82 → False := neg_total

theorem c2739 (m : Model) : ¬ m.v 82 ≤ m.v 123 → ¬ m.v 123 ≤ m.v 82 → False := neg_total

theorem c2740 (m : Model) : ¬ m.v 82 ≤ m.v 124 → ¬ m.v 124 ≤ m.v 82 → False := neg_total

theorem c2741 (m : Model) : ¬ m.v 82 ≤ m.v 131 → ¬ m.v 131 ≤ m.v 82 → False := neg_total

theorem c2743 (m : Model) : ¬ m.v 82 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 82 → False := neg_total

theorem c2744 (m : Model) : ¬ m.v 82 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 82 → False := neg_total

theorem c2745 (m : Model) : ¬ m.v 82 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 82 → False := neg_total

theorem c2748 (m : Model) : ¬ m.v 83 ≤ m.v 90 → ¬ m.v 90 ≤ m.v 83 → False := neg_total

theorem c2749 (m : Model) : ¬ m.v 83 ≤ m.v 123 → ¬ m.v 123 ≤ m.v 83 → False := neg_total

theorem c2752 (m : Model) : ¬ m.v 83 ≤ m.v 132 → ¬ m.v 132 ≤ m.v 83 → False := neg_total

theorem c2753 (m : Model) : ¬ m.v 83 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 83 → False := neg_total

theorem c2755 (m : Model) : ¬ m.v 83 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 83 → False := neg_total

theorem c2757 (m : Model) : ¬ m.v 83 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 83 → False := neg_total

theorem c2759 (m : Model) : ¬ m.v 90 ≤ m.v 125 → ¬ m.v 125 ≤ m.v 90 → False := neg_total

theorem c2761 (m : Model) : ¬ m.v 90 ≤ m.v 132 → ¬ m.v 132 ≤ m.v 90 → False := neg_total

theorem c2762 (m : Model) : ¬ m.v 90 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 90 → False := neg_total

theorem c2764 (m : Model) : ¬ m.v 90 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 90 → False := neg_total

theorem c2765 (m : Model) : ¬ m.v 90 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 90 → False := neg_total

theorem c2766 (m : Model) : ¬ m.v 90 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 90 → False := neg_total

theorem c2767 (m : Model) : ¬ m.v 123 ≤ m.v 124 → ¬ m.v 124 ≤ m.v 123 → False := neg_total

theorem c2768 (m : Model) : ¬ m.v 123 ≤ m.v 125 → ¬ m.v 125 ≤ m.v 123 → False := neg_total

theorem c2769 (m : Model) : ¬ m.v 123 ≤ m.v 131 → ¬ m.v 131 ≤ m.v 123 → False := neg_total

theorem c2770 (m : Model) : ¬ m.v 123 ≤ m.v 132 → ¬ m.v 132 ≤ m.v 123 → False := neg_total

theorem c2772 (m : Model) : ¬ m.v 123 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 123 → False := neg_total

theorem c2773 (m : Model) : ¬ m.v 123 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 123 → False := neg_total

theorem c2776 (m : Model) : ¬ m.v 124 ≤ m.v 125 → ¬ m.v 125 ≤ m.v 124 → False := neg_total

theorem c2777 (m : Model) : ¬ m.v 124 ≤ m.v 131 → ¬ m.v 131 ≤ m.v 124 → False := neg_total

theorem c2779 (m : Model) : ¬ m.v 124 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 124 → False := neg_total

theorem c2780 (m : Model) : ¬ m.v 124 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 124 → False := neg_total

theorem c2781 (m : Model) : ¬ m.v 124 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 124 → False := neg_total

theorem c2784 (m : Model) : ¬ m.v 125 ≤ m.v 131 → ¬ m.v 131 ≤ m.v 125 → False := neg_total

theorem c2785 (m : Model) : ¬ m.v 125 ≤ m.v 132 → ¬ m.v 132 ≤ m.v 125 → False := neg_total

theorem c2786 (m : Model) : ¬ m.v 125 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 125 → False := neg_total

theorem c2788 (m : Model) : ¬ m.v 125 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 125 → False := neg_total

theorem c2789 (m : Model) : ¬ m.v 125 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 125 → False := neg_total

theorem c2791 (m : Model) : ¬ m.v 131 ≤ m.v 132 → ¬ m.v 132 ≤ m.v 131 → False := neg_total

theorem c2792 (m : Model) : ¬ m.v 131 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 131 → False := neg_total

theorem c2793 (m : Model) : ¬ m.v 131 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 131 → False := neg_total

theorem c2796 (m : Model) : ¬ m.v 131 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 131 → False := neg_total

theorem c2797 (m : Model) : ¬ m.v 132 ≤ m.v 139 → ¬ m.v 139 ≤ m.v 132 → False := neg_total

theorem c2798 (m : Model) : ¬ m.v 132 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 132 → False := neg_total

theorem c2799 (m : Model) : ¬ m.v 132 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 132 → False := neg_total

theorem c2801 (m : Model) : ¬ m.v 132 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 132 → False := neg_total

theorem c2802 (m : Model) : ¬ m.v 139 ≤ m.v 180 → ¬ m.v 180 ≤ m.v 139 → False := neg_total

theorem c2803 (m : Model) : ¬ m.v 139 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 139 → False := neg_total

theorem c2804 (m : Model) : ¬ m.v 139 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 139 → False := neg_total

theorem c2805 (m : Model) : ¬ m.v 139 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 139 → False := neg_total

theorem c2806 (m : Model) : ¬ m.v 180 ≤ m.v 181 → ¬ m.v 181 ≤ m.v 180 → False := neg_total

theorem c2807 (m : Model) : ¬ m.v 180 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 180 → False := neg_total

theorem c2808 (m : Model) : ¬ m.v 180 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 180 → False := neg_total

theorem c2809 (m : Model) : ¬ m.v 181 ≤ m.v 188 → ¬ m.v 188 ≤ m.v 181 → False := neg_total

theorem c2810 (m : Model) : ¬ m.v 181 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 181 → False := neg_total

theorem c2811 (m : Model) : ¬ m.v 188 ≤ m.v 237 → ¬ m.v 237 ≤ m.v 188 → False := neg_total

theorem c3023 (m : Model) : m.v 9 ≤ m.v 25 → m.v 25 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3048 (m : Model) : m.v 9 ≤ m.v 26 → m.v 26 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3060 (m : Model) : m.v 9 ≤ m.v 26 → m.v 26 ≤ m.v 74 → ¬ m.v 9 ≤ m.v 74 → False := neg_trans

theorem c3061 (m : Model) : m.v 9 ≤ m.v 26 → m.v 26 ≤ m.v 75 → ¬ m.v 9 ≤ m.v 75 → False := neg_trans

theorem c3066 (m : Model) : m.v 9 ≤ m.v 26 → m.v 26 ≤ m.v 124 → ¬ m.v 9 ≤ m.v 124 → False := neg_trans

theorem c3071 (m : Model) : m.v 9 ≤ m.v 27 → m.v 27 ≤ m.v 11 → ¬ m.v 9 ≤ m.v 11 → False := neg_trans

theorem c3080 (m : Model) : m.v 9 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 9 ≤ m.v 33 → False := neg_trans

theorem c3082 (m : Model) : m.v 9 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3089 (m : Model) : m.v 9 ≤ m.v 27 → m.v 27 ≤ m.v 90 → ¬ m.v 9 ≤ m.v 90 → False := neg_trans

theorem c3094 (m : Model) : m.v 9 ≤ m.v 27 → m.v 27 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3097 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 12 → ¬ m.v 9 ≤ m.v 12 → False := neg_trans

theorem c3098 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3099 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 17 → ¬ m.v 9 ≤ m.v 17 → False := neg_trans

theorem c3101 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 9 ≤ m.v 19 → False := neg_trans

theorem c3102 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 20 → ¬ m.v 9 ≤ m.v 20 → False := neg_trans

theorem c3106 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 9 ≤ m.v 34 → False := neg_trans

theorem c3107 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3110 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 9 ≤ m.v 74 → False := neg_trans

theorem c3118 (m : Model) : m.v 9 ≤ m.v 33 → m.v 33 ≤ m.v 132 → ¬ m.v 9 ≤ m.v 132 → False := neg_trans

theorem c3120 (m : Model) : m.v 9 ≤ m.v 34 → m.v 34 ≤ m.v 10 → ¬ m.v 9 ≤ m.v 10 → False := neg_trans

theorem c3121 (m : Model) : m.v 9 ≤ m.v 34 → m.v 34 ≤ m.v 11 → ¬ m.v 9 ≤ m.v 11 → False := neg_trans

theorem c3123 (m : Model) : m.v 9 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3127 (m : Model) : m.v 9 ≤ m.v 34 → m.v 34 ≤ m.v 20 → ¬ m.v 9 ≤ m.v 20 → False := neg_trans

theorem c3132 (m : Model) : m.v 9 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3143 (m : Model) : m.v 9 ≤ m.v 34 → m.v 34 ≤ m.v 132 → ¬ m.v 9 ≤ m.v 132 → False := neg_trans

theorem c3145 (m : Model) : m.v 9 ≤ m.v 41 → m.v 41 ≤ m.v 10 → ¬ m.v 9 ≤ m.v 10 → False := neg_trans

theorem c3146 (m : Model) : m.v 9 ≤ m.v 41 → m.v 41 ≤ m.v 11 → ¬ m.v 9 ≤ m.v 11 → False := neg_trans

theorem c3149 (m : Model) : m.v 9 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 9 ≤ m.v 17 → False := neg_trans

theorem c3163 (m : Model) : m.v 9 ≤ m.v 41 → m.v 41 ≤ m.v 83 → ¬ m.v 9 ≤ m.v 83 → False := neg_trans

theorem c3164 (m : Model) : m.v 9 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 9 ≤ m.v 90 → False := neg_trans

theorem c3168 (m : Model) : m.v 9 ≤ m.v 41 → m.v 41 ≤ m.v 132 → ¬ m.v 9 ≤ m.v 132 → False := neg_trans

theorem c3169 (m : Model) : m.v 9 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3258 (m : Model) : m.v 9 ≤ m.v 69 → m.v 69 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3277 (m : Model) : m.v 9 ≤ m.v 74 → m.v 74 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3288 (m : Model) : m.v 9 ≤ m.v 74 → m.v 74 ≤ m.v 69 → ¬ m.v 9 ≤ m.v 69 → False := neg_trans

theorem c3302 (m : Model) : m.v 9 ≤ m.v 75 → m.v 75 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3313 (m : Model) : m.v 9 ≤ m.v 75 → m.v 75 ≤ m.v 69 → ¬ m.v 9 ≤ m.v 69 → False := neg_trans

theorem c3320 (m : Model) : m.v 9 ≤ m.v 75 → m.v 75 ≤ m.v 124 → ¬ m.v 9 ≤ m.v 124 → False := neg_trans

theorem c3329 (m : Model) : m.v 9 ≤ m.v 76 → m.v 76 ≤ m.v 20 → ¬ m.v 9 ≤ m.v 20 → False := neg_trans

theorem c3335 (m : Model) : m.v 9 ≤ m.v 76 → m.v 76 ≤ m.v 66 → ¬ m.v 9 ≤ m.v 66 → False := neg_trans

theorem c3336 (m : Model) : m.v 9 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 9 ≤ m.v 67 → False := neg_trans

theorem c3343 (m : Model) : m.v 9 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 9 ≤ m.v 90 → False := neg_trans

theorem c3348 (m : Model) : m.v 9 ≤ m.v 76 → m.v 76 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3351 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 12 → ¬ m.v 9 ≤ m.v 12 → False := neg_trans

theorem c3352 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3357 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 33 → ¬ m.v 9 ≤ m.v 33 → False := neg_trans

theorem c3359 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3360 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 66 → ¬ m.v 9 ≤ m.v 66 → False := neg_trans

theorem c3362 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 9 ≤ m.v 68 → False := neg_trans

theorem c3367 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 9 ≤ m.v 83 → False := neg_trans

theorem c3372 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 132 → ¬ m.v 9 ≤ m.v 132 → False := neg_trans

theorem c3373 (m : Model) : m.v 9 ≤ m.v 82 → m.v 82 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3374 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 10 → ¬ m.v 9 ≤ m.v 10 → False := neg_trans

theorem c3375 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 11 → ¬ m.v 9 ≤ m.v 11 → False := neg_trans

theorem c3377 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3384 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3385 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 9 ≤ m.v 66 → False := neg_trans

theorem c3388 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 69 → ¬ m.v 9 ≤ m.v 69 → False := neg_trans

theorem c3397 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 9 ≤ m.v 132 → False := neg_trans

theorem c3398 (m : Model) : m.v 9 ≤ m.v 83 → m.v 83 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3399 (m : Model) : m.v 9 ≤ m.v 90 → m.v 90 ≤ m.v 10 → ¬ m.v 9 ≤ m.v 10 → False := neg_trans

theorem c3400 (m : Model) : m.v 9 ≤ m.v 90 → m.v 90 ≤ m.v 11 → ¬ m.v 9 ≤ m.v 11 → False := neg_trans

theorem c3410 (m : Model) : m.v 9 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 9 ≤ m.v 66 → False := neg_trans

theorem c3423 (m : Model) : m.v 9 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3443 (m : Model) : m.v 9 ≤ m.v 123 → m.v 123 ≤ m.v 83 → ¬ m.v 9 ≤ m.v 83 → False := neg_trans

theorem c3445 (m : Model) : m.v 9 ≤ m.v 123 → m.v 123 ≤ m.v 125 → ¬ m.v 9 ≤ m.v 125 → False := neg_trans

theorem c3450 (m : Model) : m.v 9 ≤ m.v 124 → m.v 124 ≤ m.v 12 → ¬ m.v 9 ≤ m.v 12 → False := neg_trans

theorem c3455 (m : Model) : m.v 9 ≤ m.v 124 → m.v 124 ≤ m.v 25 → ¬ m.v 9 ≤ m.v 25 → False := neg_trans

theorem c3461 (m : Model) : m.v 9 ≤ m.v 124 → m.v 124 ≤ m.v 67 → ¬ m.v 9 ≤ m.v 67 → False := neg_trans

theorem c3477 (m : Model) : m.v 9 ≤ m.v 125 → m.v 125 ≤ m.v 18 → ¬ m.v 9 ≤ m.v 18 → False := neg_trans

theorem c3483 (m : Model) : m.v 9 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 9 ≤ m.v 34 → False := neg_trans

theorem c3485 (m : Model) : m.v 9 ≤ m.v 125 → m.v 125 ≤ m.v 66 → ¬ m.v 9 ≤ m.v 66 → False := neg_trans

theorem c3486 (m : Model) : m.v 9 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 9 ≤ m.v 67 → False := neg_trans

theorem c3493 (m : Model) : m.v 9 ≤ m.v 125 → m.v 125 ≤ m.v 90 → ¬ m.v 9 ≤ m.v 90 → False := neg_trans

theorem c3498 (m : Model) : m.v 9 ≤ m.v 125 → m.v 125 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3499 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 11 → ¬ m.v 9 ≤ m.v 11 → False := neg_trans

theorem c3501 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 17 → ¬ m.v 9 ≤ m.v 17 → False := neg_trans

theorem c3502 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 18 → ¬ m.v 9 ≤ m.v 18 → False := neg_trans

theorem c3503 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 19 → ¬ m.v 9 ≤ m.v 19 → False := neg_trans

theorem c3504 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 20 → ¬ m.v 9 ≤ m.v 20 → False := neg_trans

theorem c3508 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 34 → ¬ m.v 9 ≤ m.v 34 → False := neg_trans

theorem c3509 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3512 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 68 → ¬ m.v 9 ≤ m.v 68 → False := neg_trans

theorem c3522 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 132 → ¬ m.v 9 ≤ m.v 132 → False := neg_trans

theorem c3523 (m : Model) : m.v 9 ≤ m.v 131 → m.v 131 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3525 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3526 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 9 ≤ m.v 17 → False := neg_trans

theorem c3530 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 9 ≤ m.v 25 → False := neg_trans

theorem c3534 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 9 ≤ m.v 41 → False := neg_trans

theorem c3535 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 9 ≤ m.v 66 → False := neg_trans

theorem c3538 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 69 → ¬ m.v 9 ≤ m.v 69 → False := neg_trans

theorem c3542 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 9 ≤ m.v 83 → False := neg_trans

theorem c3543 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 90 → ¬ m.v 9 ≤ m.v 90 → False := neg_trans

theorem c3548 (m : Model) : m.v 9 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 9 ≤ m.v 139 → False := neg_trans

theorem c3549 (m : Model) : m.v 9 ≤ m.v 139 → m.v 139 ≤ m.v 12 → ¬ m.v 9 ≤ m.v 12 → False := neg_trans

theorem c3550 (m : Model) : m.v 9 ≤ m.v 139 → m.v 139 ≤ m.v 13 → ¬ m.v 9 ≤ m.v 13 → False := neg_trans

theorem c3551 (m : Model) : m.v 9 ≤ m.v 139 → m.v 139 ≤ m.v 17 → ¬ m.v 9 ≤ m.v 17 → False := neg_trans

theorem c3552 (m : Model) : m.v 9 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 9 ≤ m.v 18 → False := neg_trans

theorem c3560 (m : Model) : m.v 9 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 9 ≤ m.v 66 → False := neg_trans

theorem c3581 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 25 → ¬ m.v 10 ≤ m.v 25 → False := neg_trans

theorem c3582 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 26 → ¬ m.v 10 ≤ m.v 26 → False := neg_trans

theorem c3583 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c3584 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 33 → ¬ m.v 10 ≤ m.v 33 → False := neg_trans

theorem c3585 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 34 → ¬ m.v 10 ≤ m.v 34 → False := neg_trans

theorem c3586 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_trans

theorem c3591 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 74 → ¬ m.v 10 ≤ m.v 74 → False := neg_trans

theorem c3592 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 75 → ¬ m.v 10 ≤ m.v 75 → False := neg_trans

theorem c3593 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 76 → ¬ m.v 10 ≤ m.v 76 → False := neg_trans

theorem c3594 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 82 → ¬ m.v 10 ≤ m.v 82 → False := neg_trans

theorem c3595 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 83 → ¬ m.v 10 ≤ m.v 83 → False := neg_trans

theorem c3596 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 90 → ¬ m.v 10 ≤ m.v 90 → False := neg_trans

theorem c3598 (m : Model) : m.v 10 ≤ m.v 9 → m.v 9 ≤ m.v 124 → ¬ m.v 10 ≤ m.v 124 → False := neg_trans

theorem c3636 (m : Model) : m.v 10 ≤ m.v 12 → m.v 12 ≤ m.v 33 → ¬ m.v 10 ≤ m.v 33 → False := neg_trans

theorem c3646 (m : Model) : m.v 10 ≤ m.v 12 → m.v 12 ≤ m.v 82 → ¬ m.v 10 ≤ m.v 82 → False := neg_trans

theorem c3657 (m : Model) : m.v 10 ≤ m.v 13 → m.v 13 ≤ m.v 19 → ¬ m.v 10 ≤ m.v 19 → False := neg_trans

theorem c3673 (m : Model) : m.v 10 ≤ m.v 13 → m.v 13 ≤ m.v 83 → ¬ m.v 10 ≤ m.v 83 → False := neg_trans

theorem c3713 (m : Model) : m.v 10 ≤ m.v 18 → m.v 18 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c3726 (m : Model) : m.v 10 ≤ m.v 18 → m.v 18 ≤ m.v 125 → ¬ m.v 10 ≤ m.v 125 → False := neg_trans

theorem c3731 (m : Model) : m.v 10 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans

theorem c3735 (m : Model) : m.v 10 ≤ m.v 19 → m.v 19 ≤ m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_trans

theorem c3737 (m : Model) : m.v 10 ≤ m.v 19 → m.v 19 ≤ m.v 26 → ¬ m.v 10 ≤ m.v 26 → False := neg_trans

theorem c3738 (m : Model) : m.v 10 ≤ m.v 19 → m.v 19 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c3757 (m : Model) : m.v 10 ≤ m.v 20 → m.v 20 ≤ m.v 13 → ¬ m.v 10 ≤ m.v 13 → False := neg_trans

theorem c3763 (m : Model) : m.v 10 ≤ m.v 20 → m.v 20 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c3766 (m : Model) : m.v 10 ≤ m.v 20 → m.v 20 ≤ m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_trans

theorem c3773 (m : Model) : m.v 10 ≤ m.v 20 → m.v 20 ≤ m.v 90 → ¬ m.v 10 ≤ m.v 90 → False := neg_trans

theorem c3778 (m : Model) : m.v 10 ≤ m.v 20 → m.v 20 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c3786 (m : Model) : m.v 10 ≤ m.v 25 → m.v 25 ≤ m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_trans

theorem c3832 (m : Model) : m.v 10 ≤ m.v 27 → m.v 27 ≤ m.v 11 → ¬ m.v 10 ≤ m.v 11 → False := neg_trans

theorem c3859 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans

theorem c3863 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 10 ≤ m.v 19 → False := neg_trans

theorem c3864 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_trans

theorem c3867 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 27 → ¬ m.v 10 ≤ m.v 27 → False := neg_trans

theorem c3868 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 10 ≤ m.v 34 → False := neg_trans

theorem c3869 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_trans

theorem c3872 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 10 ≤ m.v 74 → False := neg_trans

theorem c3879 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_trans

theorem c3880 (m : Model) : m.v 10 ≤ m.v 33 → m.v 33 ≤ m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_trans

theorem c3884 (m : Model) : m.v 10 ≤ m.v 34 → m.v 34 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans

theorem c3885 (m : Model) : m.v 10 ≤ m.v 34 → m.v 34 ≤ m.v 13 → ¬ m.v 10 ≤ m.v 13 → False := neg_trans

theorem c3886 (m : Model) : m.v 10 ≤ m.v 34 → m.v 34 ≤ m.v 17 → ¬ m.v 10 ≤ m.v 17 → False := neg_trans

theorem c3894 (m : Model) : m.v 10 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 10 ≤ m.v 41 → False := neg_trans

theorem c3904 (m : Model) : m.v 10 ≤ m.v 34 → m.v 34 ≤ m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_trans

theorem c3906 (m : Model) : m.v 10 ≤ m.v 34 → m.v 34 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c3908 (m : Model) : m.v 10 ≤ m.v 41 → m.v 41 ≤ m.v 11 → ¬ m.v 10 ≤ m.v 11 → False := neg_trans

theorem c3910 (m : Model) : m.v 10 ≤ m.v 41 → m.v 41 ≤ m.v 13 → ¬ m.v 10 ≤ m.v 13 → False := neg_trans

theorem c3911 (m : Model) : m.v 10 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 10 ≤ m.v 17 → False := neg_trans

theorem c3926 (m : Model) : m.v 10 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 10 ≤ m.v 90 → False := neg_trans

theorem c3929 (m : Model) : m.v 10 ≤ m.v 41 → m.v 41 ≤ m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_trans

theorem c3930 (m : Model) : m.v 10 ≤ m.v 41 → m.v 41 ≤ m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_trans

theorem c3931 (m : Model) : m.v 10 ≤ m.v 41 → m.v 41 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c3974 (m : Model) : m.v 10 ≤ m.v 67 → m.v 67 ≤ m.v 76 → ¬ m.v 10 ≤ m.v 76 → False := neg_trans

theorem c3985 (m : Model) : m.v 10 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans

theorem c3989 (m : Model) : m.v 10 ≤ m.v 68 → m.v 68 ≤ m.v 19 → ¬ m.v 10 ≤ m.v 19 → False := neg_trans

theorem c3996 (m : Model) : m.v 10 ≤ m.v 68 → m.v 68 ≤ m.v 69 → ¬ m.v 10 ≤ m.v 69 → False := neg_trans

theorem c3998 (m : Model) : m.v 10 ≤ m.v 68 → m.v 68 ≤ m.v 75 → ¬ m.v 10 ≤ m.v 75 → False := neg_trans

theorem c3999 (m : Model) : m.v 10 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 10 ≤ m.v 76 → False := neg_trans

theorem c4009 (m : Model) : m.v 10 ≤ m.v 69 → m.v 69 ≤ m.v 11 → ¬ m.v 10 ≤ m.v 11 → False := neg_trans

theorem c4015 (m : Model) : m.v 10 ≤ m.v 69 → m.v 69 ≤ m.v 20 → ¬ m.v 10 ≤ m.v 20 → False := neg_trans

theorem c4024 (m : Model) : m.v 10 ≤ m.v 69 → m.v 69 ≤ m.v 76 → ¬ m.v 10 ≤ m.v 76 → False := neg_trans

theorem c4027 (m : Model) : m.v 10 ≤ m.v 69 → m.v 69 ≤ m.v 90 → ¬ m.v 10 ≤ m.v 90 → False := neg_trans

theorem c4032 (m : Model) : m.v 10 ≤ m.v 69 → m.v 69 ≤ m.v 188 → ¬ m.v 10 ≤ m.v 188 → False := neg_trans

theorem c4043 (m : Model) : m.v 10 ≤ m.v 74 → m.v 74 ≤ m.v 34 → ¬ m.v 10 ≤ m.v 34 → False := neg_trans

theorem c4113 (m : Model) : m.v 10 ≤ m.v 82 → m.v 82 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans

theorem c4124 (m : Model) : m.v 10 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 10 ≤ m.v 68 → False := neg_trans

theorem c4125 (m : Model) : m.v 10 ≤ m.v 82 → m.v 82 ≤ m.v 69 → ¬ m.v 10 ≤ m.v 69 → False := neg_trans

theorem c4129 (m : Model) : m.v 10 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 10 ≤ m.v 83 → False := neg_trans

theorem c4133 (m : Model) : m.v 10 ≤ m.v 82 → m.v 82 ≤ m.v 180 → ¬ m.v 10 ≤ m.v 180 → False := neg_trans

theorem c4134 (m : Model) : m.v 10 ≤ m.v 82 → m.v 82 ≤ m.v 181 → ¬ m.v 10 ≤ m.v 181 → False := neg_trans

theorem c4137 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 11 → ¬ m.v 10 ≤ m.v 11 → False := neg_trans

theorem c4138 (m : Model) : m.v 10 ≤ m.v 83 → m.v 83 ≤ m.v 12 → ¬ m.v 10 ≤ m.v 12 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
