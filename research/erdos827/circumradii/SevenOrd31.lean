import SevenMixPerm
import NineBase

/-! Order and collision clauses on seven squared parameters. -/

namespace RectangularCircumradii.Signed.SevenMix

set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

theorem c26467 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26468 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26469 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26470 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26472 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c26476 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c26477 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26480 (m : Model) : m.v 180 ≤ m.v 11 → m.v 11 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26484 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 10 → ¬ m.v 180 ≤ m.v 10 → False := neg_trans

theorem c26485 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26486 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 17 → ¬ m.v 180 ≤ m.v 17 → False := neg_trans

theorem c26487 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c26489 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c26491 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 27 → ¬ m.v 180 ≤ m.v 27 → False := neg_trans

theorem c26492 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26493 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26494 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26495 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26496 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 67 → ¬ m.v 180 ≤ m.v 67 → False := neg_trans

theorem c26498 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 74 → ¬ m.v 180 ≤ m.v 74 → False := neg_trans

theorem c26501 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c26502 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26503 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26505 (m : Model) : m.v 180 ≤ m.v 12 → m.v 12 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26509 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 10 → ¬ m.v 180 ≤ m.v 10 → False := neg_trans

theorem c26510 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26511 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26513 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26515 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c26517 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26518 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26519 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26524 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c26527 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c26529 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26530 (m : Model) : m.v 180 ≤ m.v 17 → m.v 17 ≤ m.v 132 → ¬ m.v 180 ≤ m.v 132 → False := neg_trans

theorem c26542 (m : Model) : m.v 180 ≤ m.v 18 → m.v 18 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26544 (m : Model) : m.v 180 ≤ m.v 18 → m.v 18 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26545 (m : Model) : m.v 180 ≤ m.v 18 → m.v 18 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26547 (m : Model) : m.v 180 ≤ m.v 18 → m.v 18 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c26550 (m : Model) : m.v 180 ≤ m.v 18 → m.v 18 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26554 (m : Model) : m.v 180 ≤ m.v 18 → m.v 18 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26561 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26564 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c26565 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c26567 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26568 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26570 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26571 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 67 → ¬ m.v 180 ≤ m.v 67 → False := neg_trans

theorem c26578 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 125 → ¬ m.v 180 ≤ m.v 125 → False := neg_trans

theorem c26579 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26580 (m : Model) : m.v 180 ≤ m.v 19 → m.v 19 ≤ m.v 132 → ¬ m.v 180 ≤ m.v 132 → False := neg_trans

theorem c26627 (m : Model) : m.v 180 ≤ m.v 26 → m.v 26 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26636 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 10 → ¬ m.v 180 ≤ m.v 10 → False := neg_trans

theorem c26638 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26640 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c26641 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26644 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26645 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26646 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26647 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26651 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26652 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26654 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c26656 (m : Model) : m.v 180 ≤ m.v 27 → m.v 27 ≤ m.v 132 → ¬ m.v 180 ≤ m.v 132 → False := neg_trans

theorem c26662 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26666 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26670 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26671 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26674 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 74 → ¬ m.v 180 ≤ m.v 74 → False := neg_trans

theorem c26675 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c26679 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 123 → ¬ m.v 180 ≤ m.v 123 → False := neg_trans

theorem c26680 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c26683 (m : Model) : m.v 180 ≤ m.v 33 → m.v 33 ≤ m.v 139 → ¬ m.v 180 ≤ m.v 139 → False := neg_trans

theorem c26688 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26692 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26697 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26702 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26703 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26704 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 123 → ¬ m.v 180 ≤ m.v 123 → False := neg_trans

theorem c26706 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26707 (m : Model) : m.v 180 ≤ m.v 34 → m.v 34 ≤ m.v 132 → ¬ m.v 180 ≤ m.v 132 → False := neg_trans

theorem c26713 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26714 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26715 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 17 → ¬ m.v 180 ≤ m.v 17 → False := neg_trans

theorem c26716 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c26717 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26718 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c26721 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26723 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c26724 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c26725 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 76 → ¬ m.v 180 ≤ m.v 76 → False := neg_trans

theorem c26726 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c26727 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26728 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26729 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c26731 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26733 (m : Model) : m.v 180 ≤ m.v 41 → m.v 41 ≤ m.v 139 → ¬ m.v 180 ≤ m.v 139 → False := neg_trans

theorem c26738 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26739 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26740 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 17 → ¬ m.v 180 ≤ m.v 17 → False := neg_trans

theorem c26741 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c26742 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26745 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 27 → ¬ m.v 180 ≤ m.v 27 → False := neg_trans

theorem c26749 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c26752 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26753 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26757 (m : Model) : m.v 180 ≤ m.v 66 → m.v 66 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26767 (m : Model) : m.v 180 ≤ m.v 67 → m.v 67 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26769 (m : Model) : m.v 180 ≤ m.v 67 → m.v 67 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26772 (m : Model) : m.v 180 ≤ m.v 67 → m.v 67 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c26773 (m : Model) : m.v 180 ≤ m.v 67 → m.v 67 ≤ m.v 74 → ¬ m.v 180 ≤ m.v 74 → False := neg_trans

theorem c26781 (m : Model) : m.v 180 ≤ m.v 67 → m.v 67 ≤ m.v 125 → ¬ m.v 180 ≤ m.v 125 → False := neg_trans

theorem c26782 (m : Model) : m.v 180 ≤ m.v 67 → m.v 67 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26789 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26793 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c26794 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26796 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26799 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c26800 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 76 → ¬ m.v 180 ≤ m.v 76 → False := neg_trans

theorem c26801 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c26802 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26807 (m : Model) : m.v 180 ≤ m.v 68 → m.v 68 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26840 (m : Model) : m.v 180 ≤ m.v 75 → m.v 75 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26847 (m : Model) : m.v 180 ≤ m.v 75 → m.v 75 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26852 (m : Model) : m.v 180 ≤ m.v 75 → m.v 75 ≤ m.v 76 → ¬ m.v 180 ≤ m.v 76 → False := neg_trans

theorem c26868 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c26869 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c26870 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 27 → ¬ m.v 180 ≤ m.v 27 → False := neg_trans

theorem c26871 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26872 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26873 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26874 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 67 → ¬ m.v 180 ≤ m.v 67 → False := neg_trans

theorem c26875 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c26878 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c26879 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26880 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26881 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 123 → ¬ m.v 180 ≤ m.v 123 → False := neg_trans

theorem c26884 (m : Model) : m.v 180 ≤ m.v 76 → m.v 76 ≤ m.v 132 → ¬ m.v 180 ≤ m.v 132 → False := neg_trans

theorem c26893 (m : Model) : m.v 180 ≤ m.v 82 → m.v 82 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26901 (m : Model) : m.v 180 ≤ m.v 82 → m.v 82 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c26905 (m : Model) : m.v 180 ≤ m.v 82 → m.v 82 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c26915 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 10 → ¬ m.v 180 ≤ m.v 10 → False := neg_trans

theorem c26916 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26917 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c26919 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c26920 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 27 → ¬ m.v 180 ≤ m.v 27 → False := neg_trans

theorem c26921 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26922 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26923 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c26924 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26926 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c26931 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c26934 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26935 (m : Model) : m.v 180 ≤ m.v 83 → m.v 83 ≤ m.v 132 → ¬ m.v 180 ≤ m.v 132 → False := neg_trans

theorem c26941 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c26943 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c26944 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c26945 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 27 → ¬ m.v 180 ≤ m.v 27 → False := neg_trans

theorem c26946 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c26947 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c26949 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c26950 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 67 → ¬ m.v 180 ≤ m.v 67 → False := neg_trans

theorem c26957 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c26959 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c26961 (m : Model) : m.v 180 ≤ m.v 90 → m.v 90 ≤ m.v 139 → ¬ m.v 180 ≤ m.v 139 → False := neg_trans

theorem c26997 (m : Model) : m.v 180 ≤ m.v 124 → m.v 124 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c27019 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c27020 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c27021 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c27022 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c27023 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 27 → ¬ m.v 180 ≤ m.v 27 → False := neg_trans

theorem c27024 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c27025 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c27027 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 67 → ¬ m.v 180 ≤ m.v 67 → False := neg_trans

theorem c27028 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c27029 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 74 → ¬ m.v 180 ≤ m.v 74 → False := neg_trans

theorem c27030 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c27031 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 76 → ¬ m.v 180 ≤ m.v 76 → False := neg_trans

theorem c27032 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c27036 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c27037 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 132 → ¬ m.v 180 ≤ m.v 132 → False := neg_trans

theorem c27038 (m : Model) : m.v 180 ≤ m.v 125 → m.v 125 ≤ m.v 139 → ¬ m.v 180 ≤ m.v 139 → False := neg_trans

theorem c27046 (m : Model) : m.v 180 ≤ m.v 131 → m.v 131 ≤ m.v 19 → ¬ m.v 180 ≤ m.v 19 → False := neg_trans

theorem c27049 (m : Model) : m.v 180 ≤ m.v 131 → m.v 131 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c27068 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c27069 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 17 → ¬ m.v 180 ≤ m.v 17 → False := neg_trans

theorem c27072 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c27074 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c27076 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c27077 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c27079 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 68 → ¬ m.v 180 ≤ m.v 68 → False := neg_trans

theorem c27080 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 74 → ¬ m.v 180 ≤ m.v 74 → False := neg_trans

theorem c27081 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 76 → ¬ m.v 180 ≤ m.v 76 → False := neg_trans

theorem c27082 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c27083 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 83 → ¬ m.v 180 ≤ m.v 83 → False := neg_trans

theorem c27089 (m : Model) : m.v 180 ≤ m.v 132 → m.v 132 ≤ m.v 139 → ¬ m.v 180 ≤ m.v 139 → False := neg_trans

theorem c27095 (m : Model) : m.v 180 ≤ m.v 139 → m.v 139 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c27097 (m : Model) : m.v 180 ≤ m.v 139 → m.v 139 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c27099 (m : Model) : m.v 180 ≤ m.v 139 → m.v 139 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c27102 (m : Model) : m.v 180 ≤ m.v 139 → m.v 139 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c27103 (m : Model) : m.v 180 ≤ m.v 139 → m.v 139 ≤ m.v 67 → ¬ m.v 180 ≤ m.v 67 → False := neg_trans

theorem c27118 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 10 → ¬ m.v 180 ≤ m.v 10 → False := neg_trans

theorem c27119 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c27120 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 17 → ¬ m.v 180 ≤ m.v 17 → False := neg_trans

theorem c27121 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c27123 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c27125 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c27126 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 34 → ¬ m.v 180 ≤ m.v 34 → False := neg_trans

theorem c27127 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c27128 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c27129 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 67 → ¬ m.v 180 ≤ m.v 67 → False := neg_trans

theorem c27131 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c27132 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 76 → ¬ m.v 180 ≤ m.v 76 → False := neg_trans

theorem c27133 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c27135 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c27137 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c27139 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c27141 (m : Model) : m.v 180 ≤ m.v 181 → m.v 181 ≤ m.v 139 → ¬ m.v 180 ≤ m.v 139 → False := neg_trans

theorem c27144 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 10 → ¬ m.v 180 ≤ m.v 10 → False := neg_trans

theorem c27145 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c27148 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c27151 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c27153 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 41 → ¬ m.v 180 ≤ m.v 41 → False := neg_trans

theorem c27154 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 66 → ¬ m.v 180 ≤ m.v 66 → False := neg_trans

theorem c27156 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 74 → ¬ m.v 180 ≤ m.v 74 → False := neg_trans

theorem c27157 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans

theorem c27159 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 82 → ¬ m.v 180 ≤ m.v 82 → False := neg_trans

theorem c27161 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 90 → ¬ m.v 180 ≤ m.v 90 → False := neg_trans

theorem c27162 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 123 → ¬ m.v 180 ≤ m.v 123 → False := neg_trans

theorem c27163 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 124 → ¬ m.v 180 ≤ m.v 124 → False := neg_trans

theorem c27165 (m : Model) : m.v 180 ≤ m.v 188 → m.v 188 ≤ m.v 131 → ¬ m.v 180 ≤ m.v 131 → False := neg_trans

theorem c27170 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 11 → ¬ m.v 180 ≤ m.v 11 → False := neg_trans

theorem c27171 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 12 → ¬ m.v 180 ≤ m.v 12 → False := neg_trans

theorem c27172 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 18 → ¬ m.v 180 ≤ m.v 18 → False := neg_trans

theorem c27174 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 25 → ¬ m.v 180 ≤ m.v 25 → False := neg_trans

theorem c27175 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 26 → ¬ m.v 180 ≤ m.v 26 → False := neg_trans

theorem c27177 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 33 → ¬ m.v 180 ≤ m.v 33 → False := neg_trans

theorem c27182 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 74 → ¬ m.v 180 ≤ m.v 74 → False := neg_trans

theorem c27183 (m : Model) : m.v 180 ≤ m.v 237 → m.v 237 ≤ m.v 75 → ¬ m.v 180 ≤ m.v 75 → False := neg_trans


end RectangularCircumradii.Signed.SevenMix
