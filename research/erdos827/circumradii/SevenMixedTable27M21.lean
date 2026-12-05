import SevenMixedTable27M20
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_5_0_16 : Floor4 α 0 5 0 16 1187 :=
  floor4_step 0 5 0 16 1187 0 904 0 904 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_16) (fun _ => floor_zero _) (fun _ => v0_5_0_15) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_15 : Floor4 α 0 5 1 15 909 :=
  floor4_step 0 5 1 15 909 0 679 904 683 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_15) (fun _ => v0_5_0_15) (fun _ => v0_5_1_14) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_14 : Floor4 α 0 5 2 14 752 :=
  floor4_step 0 5 2 14 752 0 555 683 563 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_14) (fun _ => v0_5_1_14) (fun _ => v0_5_2_13) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_13 : Floor4 α 0 5 3 13 662 :=
  floor4_step 0 5 3 13 662 0 486 563 497 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_13) (fun _ => v0_5_2_13) (fun _ => v0_5_3_12) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_12 : Floor4 α 0 5 4 12 609 :=
  floor4_step 0 5 4 12 609 0 447 497 460 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_12) (fun _ => v0_5_3_12) (fun _ => v0_5_4_11) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_11 : Floor4 α 0 5 5 11 579 :=
  floor4_step 0 5 5 11 579 0 424 460 439 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_11) (fun _ => v0_5_4_11) (fun _ => v0_5_5_10) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_10 : Floor4 α 0 5 6 10 561 :=
  floor4_step 0 5 6 10 561 0 410 439 428 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_10) (fun _ => v0_5_5_10) (fun _ => v0_5_6_9) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_9 : Floor4 α 0 5 7 9 551 :=
  floor4_step 0 5 7 9 551 0 402 428 423 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_9) (fun _ => v0_5_6_9) (fun _ => v0_5_7_8) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_8 : Floor4 α 0 5 8 8 548 :=
  floor4_step 0 5 8 8 548 0 399 423 423 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_8) (fun _ => v0_5_7_8) (fun _ => v0_5_8_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_9_7 : Floor4 α 0 5 9 7 551 :=
  floor4_step 0 5 9 7 551 0 402 423 428 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_9_7) (fun _ => v0_5_8_7) (fun _ => v0_5_9_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_10_6 : Floor4 α 0 5 10 6 561 :=
  floor4_step 0 5 10 6 561 0 410 428 439 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_10_6) (fun _ => v0_5_9_6) (fun _ => v0_5_10_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_11_5 : Floor4 α 0 5 11 5 579 :=
  floor4_step 0 5 11 5 579 0 424 439 460 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_11_5) (fun _ => v0_5_10_5) (fun _ => v0_5_11_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_12_4 : Floor4 α 0 5 12 4 609 :=
  floor4_step 0 5 12 4 609 0 447 460 497 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_12_4) (fun _ => v0_5_11_4) (fun _ => v0_5_12_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_13_3 : Floor4 α 0 5 13 3 662 :=
  floor4_step 0 5 13 3 662 0 486 497 563 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_13_3) (fun _ => v0_5_12_3) (fun _ => v0_5_13_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_14_2 : Floor4 α 0 5 14 2 752 :=
  floor4_step 0 5 14 2 752 0 555 563 683 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_14_2) (fun _ => v0_5_13_2) (fun _ => v0_5_14_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_15_1 : Floor4 α 0 5 15 1 909 :=
  floor4_step 0 5 15 1 909 0 679 683 904 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_15_1) (fun _ => v0_5_14_1) (fun _ => v0_5_15_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_16_0 : Floor4 α 0 5 16 0 1187 :=
  floor4_step 0 5 16 0 1187 0 904 904 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_16_0) (fun _ => v0_5_15_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_6_0_15 : Floor4 α 0 6 0 15 1187 :=
  floor4_step 0 6 0 15 1187 0 904 0 904 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_0_15) (fun _ => floor_zero _) (fun _ => v0_6_0_14) (fun _ => floor_zero _) (by decide)
theorem v0_6_1_14 : Floor4 α 0 6 1 14 919 :=
  floor4_step 0 6 1 14 919 0 683 904 692 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_1_14) (fun _ => v0_6_0_14) (fun _ => v0_6_1_13) (fun _ => floor_zero _) (by decide)
theorem v0_6_2_13 : Floor4 α 0 6 2 13 769 :=
  floor4_step 0 6 2 13 769 0 563 692 580 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_2_13) (fun _ => v0_6_1_13) (fun _ => v0_6_2_12) (fun _ => floor_zero _) (by decide)
theorem v0_6_3_12 : Floor4 α 0 6 3 12 686 :=
  floor4_step 0 6 3 12 686 0 497 580 520 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_3_12) (fun _ => v0_6_2_12) (fun _ => v0_6_3_11) (fun _ => floor_zero _) (by decide)
theorem v0_6_4_11 : Floor4 α 0 6 4 11 638 :=
  floor4_step 0 6 4 11 638 0 460 520 488 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_4_11) (fun _ => v0_6_3_11) (fun _ => v0_6_4_10) (fun _ => floor_zero _) (by decide)
theorem v0_6_5_10 : Floor4 α 0 6 5 10 611 :=
  floor4_step 0 6 5 10 611 0 439 488 470 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_5_10) (fun _ => v0_6_4_10) (fun _ => v0_6_5_9) (fun _ => floor_zero _) (by decide)
theorem v0_6_6_9 : Floor4 α 0 6 6 9 598 :=
  floor4_step 0 6 6 9 598 0 428 470 463 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_6_9) (fun _ => v0_6_5_9) (fun _ => v0_6_6_8) (fun _ => floor_zero _) (by decide)
theorem v0_6_7_8 : Floor4 α 0 6 7 8 592 :=
  floor4_step 0 6 7 8 592 0 423 463 460 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_7_8) (fun _ => v0_6_6_8) (fun _ => v0_6_7_7) (fun _ => floor_zero _) (by decide)
theorem v0_6_8_7 : Floor4 α 0 6 8 7 592 :=
  floor4_step 0 6 8 7 592 0 423 460 463 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_8_7) (fun _ => v0_6_7_7) (fun _ => v0_6_8_6) (fun _ => floor_zero _) (by decide)
theorem v0_6_9_6 : Floor4 α 0 6 9 6 598 :=
  floor4_step 0 6 9 6 598 0 428 463 470 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_9_6) (fun _ => v0_6_8_6) (fun _ => v0_6_9_5) (fun _ => floor_zero _) (by decide)
theorem v0_6_10_5 : Floor4 α 0 6 10 5 611 :=
  floor4_step 0 6 10 5 611 0 439 470 488 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_10_5) (fun _ => v0_6_9_5) (fun _ => v0_6_10_4) (fun _ => floor_zero _) (by decide)
theorem v0_6_11_4 : Floor4 α 0 6 11 4 638 :=
  floor4_step 0 6 11 4 638 0 460 488 520 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_11_4) (fun _ => v0_6_10_4) (fun _ => v0_6_11_3) (fun _ => floor_zero _) (by decide)
theorem v0_6_12_3 : Floor4 α 0 6 12 3 686 :=
  floor4_step 0 6 12 3 686 0 497 520 580 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_12_3) (fun _ => v0_6_11_3) (fun _ => v0_6_12_2) (fun _ => floor_zero _) (by decide)
theorem v0_6_13_2 : Floor4 α 0 6 13 2 769 :=
  floor4_step 0 6 13 2 769 0 563 580 692 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_13_2) (fun _ => v0_6_12_2) (fun _ => v0_6_13_1) (fun _ => floor_zero _) (by decide)
theorem v0_6_14_1 : Floor4 α 0 6 14 1 919 :=
  floor4_step 0 6 14 1 919 0 683 692 904 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_14_1) (fun _ => v0_6_13_1) (fun _ => v0_6_14_0) (fun _ => floor_zero _) (by decide)
theorem v0_6_15_0 : Floor4 α 0 6 15 0 1187 :=
  floor4_step 0 6 15 0 1187 0 904 904 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_5_15_0) (fun _ => v0_6_14_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_5_0_14 : Floor4 α 1 5 0 14 1107 :=
  floor4_step 1 5 0 14 1107 0 837 0 837 904 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_14) (fun _ => floor_zero _) (fun _ => v1_5_0_13) (fun _ => v0_6_0_14) (by decide)
theorem v1_5_1_13 : Floor4 α 1 5 1 13 860 :=
  floor4_step 1 5 1 13 860 0 631 837 644 692 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_13) (fun _ => v1_5_0_13) (fun _ => v1_5_1_12) (fun _ => v0_6_1_13) (by decide)
theorem v1_5_2_12 : Floor4 α 1 5 2 12 725 :=
  floor4_step 1 5 2 12 725 0 522 644 544 580 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_12) (fun _ => v1_5_1_12) (fun _ => v1_5_2_11) (fun _ => v0_6_2_12) (by decide)
theorem v1_5_3_11 : Floor4 α 1 5 3 11 651 :=
  floor4_step 1 5 3 11 651 0 462 544 493 520 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_3_11) (fun _ => v1_5_2_11) (fun _ => v1_5_3_10) (fun _ => v0_6_3_11) (by decide)
theorem v1_5_4_10 : Floor4 α 1 5 4 10 612 :=
  floor4_step 1 5 4 10 612 0 430 493 468 488 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_10) (fun _ => v1_5_3_10) (fun _ => v1_5_4_9) (fun _ => v0_6_4_10) (by decide)
theorem v1_5_5_9 : Floor4 α 1 5 5 9 592 :=
  floor4_step 1 5 5 9 592 0 414 468 457 470 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_5_9) (fun _ => v1_5_4_9) (fun _ => v1_5_5_8) (fun _ => v0_6_5_9) (by decide)
theorem v1_5_6_8 : Floor4 α 1 5 6 8 583 :=
  floor4_step 1 5 6 8 583 0 405 457 453 463 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_6_8) (fun _ => v1_5_5_8) (fun _ => v1_5_6_7) (fun _ => v0_6_6_8) (by decide)
theorem v1_5_7_7 : Floor4 α 1 5 7 7 580 :=
  floor4_step 1 5 7 7 580 0 403 453 453 460 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_7_7) (fun _ => v1_5_6_7) (fun _ => v1_5_7_6) (fun _ => v0_6_7_7) (by decide)
theorem v1_5_8_6 : Floor4 α 1 5 8 6 583 :=
  floor4_step 1 5 8 6 583 0 405 453 457 463 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_8_6) (fun _ => v1_5_7_6) (fun _ => v1_5_8_5) (fun _ => v0_6_8_6) (by decide)
theorem v1_5_9_5 : Floor4 α 1 5 9 5 592 :=
  floor4_step 1 5 9 5 592 0 414 457 468 470 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_9_5) (fun _ => v1_5_8_5) (fun _ => v1_5_9_4) (fun _ => v0_6_9_5) (by decide)
theorem v1_5_10_4 : Floor4 α 1 5 10 4 612 :=
  floor4_step 1 5 10 4 612 0 430 468 493 488 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_10_4) (fun _ => v1_5_9_4) (fun _ => v1_5_10_3) (fun _ => v0_6_10_4) (by decide)
theorem v1_5_11_3 : Floor4 α 1 5 11 3 651 :=
  floor4_step 1 5 11 3 651 0 462 493 544 520 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_11_3) (fun _ => v1_5_10_3) (fun _ => v1_5_11_2) (fun _ => v0_6_11_3) (by decide)
theorem v1_5_12_2 : Floor4 α 1 5 12 2 725 :=
  floor4_step 1 5 12 2 725 0 522 544 644 580 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_12_2) (fun _ => v1_5_11_2) (fun _ => v1_5_12_1) (fun _ => v0_6_12_2) (by decide)
theorem v1_5_13_1 : Floor4 α 1 5 13 1 860 :=
  floor4_step 1 5 13 1 860 0 631 644 837 692 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_13_1) (fun _ => v1_5_12_1) (fun _ => v1_5_13_0) (fun _ => v0_6_13_1) (by decide)
theorem v1_5_14_0 : Floor4 α 1 5 14 0 1107 :=
  floor4_step 1 5 14 0 1107 0 837 837 0 904 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_14_0) (fun _ => v1_5_13_0) (fun _ => floor_zero _) (fun _ => v0_6_14_0) (by decide)
theorem v1_6_0_13 : Floor4 α 1 6 0 13 1107 :=
  floor4_step 1 6 0 13 1107 0 837 0 837 904 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_0_13) (fun _ => floor_zero _) (fun _ => v1_6_0_12) (fun _ => v0_7_0_13) (by decide)
theorem v1_6_1_12 : Floor4 α 1 6 1 12 879 :=
  floor4_step 1 6 1 12 879 0 644 837 662 707 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_1_12) (fun _ => v1_6_0_12) (fun _ => v1_6_1_11) (fun _ => v0_7_1_12) (by decide)
theorem v1_6_2_11 : Floor4 α 1 6 2 11 759 :=
  floor4_step 1 6 2 11 759 0 544 662 576 606 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_2_11) (fun _ => v1_6_1_11) (fun _ => v1_6_2_10) (fun _ => v0_7_2_11) (by decide)
theorem v1_6_3_10 : Floor4 α 1 6 3 10 698 :=
  floor4_step 1 6 3 10 698 0 493 576 536 556 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_3_10) (fun _ => v1_6_2_10) (fun _ => v1_6_3_9) (fun _ => v0_7_3_10) (by decide)
theorem v1_6_4_9 : Floor4 α 1 6 4 9 669 :=
  floor4_step 1 6 4 9 669 0 468 536 521 531 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_4_9) (fun _ => v1_6_3_9) (fun _ => v1_6_4_8) (fun _ => v0_7_4_9) (by decide)
theorem v1_6_5_8 : Floor4 α 1 6 5 8 658 :=
  floor4_step 1 6 5 8 658 0 457 521 516 520 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_5_8) (fun _ => v1_6_4_8) (fun _ => v1_6_5_7) (fun _ => v0_7_5_8) (by decide)
theorem v1_6_6_7 : Floor4 α 1 6 6 7 654 :=
  floor4_step 1 6 6 7 654 0 453 516 515 516 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_6_7) (fun _ => v1_6_5_7) (fun _ => v1_6_6_6) (fun _ => v0_7_6_7) (by decide)
theorem v1_6_7_6 : Floor4 α 1 6 7 6 654 :=
  floor4_step 1 6 7 6 654 0 453 515 516 516 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_7_6) (fun _ => v1_6_6_6) (fun _ => v1_6_7_5) (fun _ => v0_7_7_6) (by decide)
theorem v1_6_8_5 : Floor4 α 1 6 8 5 658 :=
  floor4_step 1 6 8 5 658 0 457 516 521 520 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_8_5) (fun _ => v1_6_7_5) (fun _ => v1_6_8_4) (fun _ => v0_7_8_5) (by decide)
theorem v1_6_9_4 : Floor4 α 1 6 9 4 669 :=
  floor4_step 1 6 9 4 669 0 468 521 536 531 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_9_4) (fun _ => v1_6_8_4) (fun _ => v1_6_9_3) (fun _ => v0_7_9_4) (by decide)
theorem v1_6_10_3 : Floor4 α 1 6 10 3 698 :=
  floor4_step 1 6 10 3 698 0 493 536 576 556 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_10_3) (fun _ => v1_6_9_3) (fun _ => v1_6_10_2) (fun _ => v0_7_10_3) (by decide)
theorem v1_6_11_2 : Floor4 α 1 6 11 2 759 :=
  floor4_step 1 6 11 2 759 0 544 576 662 606 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_11_2) (fun _ => v1_6_10_2) (fun _ => v1_6_11_1) (fun _ => v0_7_11_2) (by decide)
theorem v1_6_12_1 : Floor4 α 1 6 12 1 879 :=
  floor4_step 1 6 12 1 879 0 644 662 837 707 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_12_1) (fun _ => v1_6_11_1) (fun _ => v1_6_12_0) (fun _ => v0_7_12_1) (by decide)
theorem v1_6_13_0 : Floor4 α 1 6 13 0 1107 :=
  floor4_step 1 6 13 0 1107 0 837 837 0 904 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_5_13_0) (fun _ => v1_6_12_0) (fun _ => floor_zero _) (fun _ => v0_7_13_0) (by decide)
theorem v2_5_0_12 : Floor4 α 2 5 0 12 1032 :=
  floor4_step 2 5 0 12 1032 0 774 0 774 837 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_12) (fun _ => floor_zero _) (fun _ => v2_5_0_11) (fun _ => v1_6_0_12) (by decide)
theorem v2_5_1_11 : Floor4 α 2 5 1 11 827 :=
  floor4_step 2 5 1 11 827 0 599 774 619 662 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_11) (fun _ => v2_5_0_11) (fun _ => v2_5_1_10) (fun _ => v1_6_1_11) (by decide)
theorem v2_5_2_10 : Floor4 α 2 5 2 10 726 :=
  floor4_step 2 5 2 10 726 0 512 619 550 576 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_10) (fun _ => v2_5_1_10) (fun _ => v2_5_2_9) (fun _ => v1_6_2_10) (by decide)
theorem v2_5_3_9 : Floor4 α 2 5 3 9 680 :=
  floor4_step 2 5 3 9 680 0 472 550 524 536 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_9) (fun _ => v2_5_2_9) (fun _ => v2_5_3_8) (fun _ => v1_6_3_9) (by decide)
theorem v2_5_4_8 : Floor4 α 2 5 4 8 663 :=
  floor4_step 2 5 4 8 663 0 456 524 517 521 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_8) (fun _ => v2_5_3_8) (fun _ => v2_5_4_7) (fun _ => v1_6_4_8) (by decide)
theorem v2_5_5_7 : Floor4 α 2 5 5 7 658 :=
  floor4_step 2 5 5 7 658 0 451 517 517 516 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_5_7) (fun _ => v2_5_4_7) (fun _ => v2_5_5_6) (fun _ => v1_6_5_7) (by decide)
theorem v2_5_6_6 : Floor4 α 2 5 6 6 658 :=
  floor4_step 2 5 6 6 658 0 451 517 517 515 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_6_6) (fun _ => v2_5_5_6) (fun _ => v2_5_6_5) (fun _ => v1_6_6_6) (by decide)
theorem v2_5_7_5 : Floor4 α 2 5 7 5 658 :=
  floor4_step 2 5 7 5 658 0 451 517 517 516 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_7_5) (fun _ => v2_5_6_5) (fun _ => v2_5_7_4) (fun _ => v1_6_7_5) (by decide)
theorem v2_5_8_4 : Floor4 α 2 5 8 4 663 :=
  floor4_step 2 5 8 4 663 0 456 517 524 521 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_8_4) (fun _ => v2_5_7_4) (fun _ => v2_5_8_3) (fun _ => v1_6_8_4) (by decide)
theorem v2_5_9_3 : Floor4 α 2 5 9 3 680 :=
  floor4_step 2 5 9 3 680 0 472 524 550 536 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_9_3) (fun _ => v2_5_8_3) (fun _ => v2_5_9_2) (fun _ => v1_6_9_3) (by decide)
theorem v2_5_10_2 : Floor4 α 2 5 10 2 726 :=
  floor4_step 2 5 10 2 726 0 512 550 619 576 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_10_2) (fun _ => v2_5_9_2) (fun _ => v2_5_10_1) (fun _ => v1_6_10_2) (by decide)
theorem v2_5_11_1 : Floor4 α 2 5 11 1 827 :=
  floor4_step 2 5 11 1 827 0 599 619 774 662 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_11_1) (fun _ => v2_5_10_1) (fun _ => v2_5_11_0) (fun _ => v1_6_11_1) (by decide)
theorem v2_5_12_0 : Floor4 α 2 5 12 0 1032 :=
  floor4_step 2 5 12 0 1032 0 774 774 0 837 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_12_0) (fun _ => v2_5_11_0) (fun _ => floor_zero _) (fun _ => v1_6_12_0) (by decide)
theorem v2_6_0_11 : Floor4 α 2 6 0 11 1032 :=
  floor4_step 2 6 0 11 1032 0 774 0 774 837 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_0_11) (fun _ => floor_zero _) (fun _ => v2_6_0_10) (fun _ => v1_7_0_11) (by decide)
theorem v2_6_1_10 : Floor4 α 2 6 1 10 855 :=
  floor4_step 2 6 1 10 855 0 619 774 645 684 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_1_10) (fun _ => v2_6_0_10) (fun _ => v2_6_1_9) (fun _ => v1_7_1_10) (by decide)
theorem v2_6_2_9 : Floor4 α 2 6 2 9 776 :=
  floor4_step 2 6 2 9 776 0 550 645 595 617 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_2_9) (fun _ => v2_6_1_9) (fun _ => v2_6_2_8) (fun _ => v1_7_2_9) (by decide)
theorem v2_6_3_8 : Floor4 α 2 6 3 8 747 :=
  floor4_step 2 6 3 8 747 0 524 595 582 591 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_3_8) (fun _ => v2_6_2_8) (fun _ => v2_6_3_7) (fun _ => v1_7_3_8) (by decide)
theorem v2_6_4_7 : Floor4 α 2 6 4 7 741 :=
  floor4_step 2 6 4 7 741 0 517 582 583 585 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_4_7) (fun _ => v2_6_3_7) (fun _ => v2_6_4_6) (fun _ => v1_7_4_7) (by decide)
theorem v2_6_5_6 : Floor4 α 2 6 5 6 742 :=
  floor4_step 2 6 5 6 742 0 517 583 585 585 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_5_6) (fun _ => v2_6_4_6) (fun _ => v2_6_5_5) (fun _ => v1_7_5_6) (by decide)
theorem v2_6_6_5 : Floor4 α 2 6 6 5 742 :=
  floor4_step 2 6 6 5 742 0 517 585 583 585 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_6_5) (fun _ => v2_6_5_5) (fun _ => v2_6_6_4) (fun _ => v1_7_6_5) (by decide)
theorem v2_6_7_4 : Floor4 α 2 6 7 4 741 :=
  floor4_step 2 6 7 4 741 0 517 583 582 585 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_7_4) (fun _ => v2_6_6_4) (fun _ => v2_6_7_3) (fun _ => v1_7_7_4) (by decide)
theorem v2_6_8_3 : Floor4 α 2 6 8 3 747 :=
  floor4_step 2 6 8 3 747 0 524 582 595 591 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_8_3) (fun _ => v2_6_7_3) (fun _ => v2_6_8_2) (fun _ => v1_7_8_3) (by decide)
theorem v2_6_9_2 : Floor4 α 2 6 9 2 776 :=
  floor4_step 2 6 9 2 776 0 550 595 645 617 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_9_2) (fun _ => v2_6_8_2) (fun _ => v2_6_9_1) (fun _ => v1_7_9_2) (by decide)
theorem v2_6_10_1 : Floor4 α 2 6 10 1 855 :=
  floor4_step 2 6 10 1 855 0 619 645 774 684 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_10_1) (fun _ => v2_6_9_1) (fun _ => v2_6_10_0) (fun _ => v1_7_10_1) (by decide)
theorem v2_6_11_0 : Floor4 α 2 6 11 0 1032 :=
  floor4_step 2 6 11 0 1032 0 774 774 0 837 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_5_11_0) (fun _ => v2_6_10_0) (fun _ => floor_zero _) (fun _ => v1_7_11_0) (by decide)
theorem v3_5_0_10 : Floor4 α 3 5 0 10 959 :=
  floor4_step 3 5 0 10 959 0 713 0 713 774 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_10) (fun _ => floor_zero _) (fun _ => v3_5_0_9) (fun _ => v2_6_0_10) (by decide)
theorem v3_5_1_9 : Floor4 α 3 5 1 9 809 :=
  floor4_step 3 5 1 9 809 0 579 713 606 645 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_9) (fun _ => v3_5_0_9) (fun _ => v3_5_1_8) (fun _ => v2_6_1_9) (by decide)
theorem v3_5_2_8 : Floor4 α 3 5 2 8 752 :=
  floor4_step 3 5 2 8 752 0 529 606 575 595 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_8) (fun _ => v3_5_1_8) (fun _ => v3_5_2_7) (fun _ => v2_6_2_8) (by decide)
theorem v3_5_3_7 : Floor4 α 3 5 3 7 739 :=
  floor4_step 3 5 3 7 739 0 516 575 575 582 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_3_7) (fun _ => v3_5_2_7) (fun _ => v3_5_3_6) (fun _ => v2_6_3_7) (by decide)
theorem v3_5_4_6 : Floor4 α 3 5 4 6 742 :=
  floor4_step 3 5 4 6 742 0 517 575 580 583 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_4_6) (fun _ => v3_5_3_6) (fun _ => v3_5_4_5) (fun _ => v2_6_4_6) (by decide)
theorem v3_5_5_5 : Floor4 α 3 5 5 5 745 :=
  floor4_step 3 5 5 5 745 0 519 580 580 585 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_5_5) (fun _ => v3_5_4_5) (fun _ => v3_5_5_4) (fun _ => v2_6_5_5) (by decide)
theorem v3_5_6_4 : Floor4 α 3 5 6 4 742 :=
  floor4_step 3 5 6 4 742 0 517 580 575 583 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_6_4) (fun _ => v3_5_5_4) (fun _ => v3_5_6_3) (fun _ => v2_6_6_4) (by decide)
theorem v3_5_7_3 : Floor4 α 3 5 7 3 739 :=
  floor4_step 3 5 7 3 739 0 516 575 575 582 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_7_3) (fun _ => v3_5_6_3) (fun _ => v3_5_7_2) (fun _ => v2_6_7_3) (by decide)
theorem v3_5_8_2 : Floor4 α 3 5 8 2 752 :=
  floor4_step 3 5 8 2 752 0 529 575 606 595 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_8_2) (fun _ => v3_5_7_2) (fun _ => v3_5_8_1) (fun _ => v2_6_8_2) (by decide)
theorem v3_5_9_1 : Floor4 α 3 5 9 1 809 :=
  floor4_step 3 5 9 1 809 0 579 606 713 645 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_9_1) (fun _ => v3_5_8_1) (fun _ => v3_5_9_0) (fun _ => v2_6_9_1) (by decide)
theorem v3_5_10_0 : Floor4 α 3 5 10 0 959 :=
  floor4_step 3 5 10 0 959 0 713 713 0 774 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_10_0) (fun _ => v3_5_9_0) (fun _ => floor_zero _) (fun _ => v2_6_10_0) (by decide)
theorem v3_6_0_9 : Floor4 α 3 6 0 9 959 :=
  floor4_step 3 6 0 9 959 0 713 0 713 774 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_0_9) (fun _ => floor_zero _) (fun _ => v3_6_0_8) (fun _ => v2_7_0_9) (by decide)
theorem v3_6_1_8 : Floor4 α 3 6 1 8 841 :=
  floor4_step 3 6 1 8 841 0 606 713 634 672 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_1_8) (fun _ => v3_6_0_8) (fun _ => v3_6_1_7) (fun _ => v2_7_1_8) (by decide)
theorem v3_6_2_7 : Floor4 α 3 6 2 7 808 :=
  floor4_step 3 6 2 7 808 0 575 634 622 642 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_2_7) (fun _ => v3_6_1_7) (fun _ => v3_6_2_6) (fun _ => v2_7_2_7) (by decide)
theorem v3_6_3_6 : Floor4 α 3 6 3 6 809 :=
  floor4_step 3 6 3 6 809 0 575 622 629 641 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_3_6) (fun _ => v3_6_2_6) (fun _ => v3_6_3_5) (fun _ => v2_7_3_6) (by decide)
theorem v3_6_4_5 : Floor4 α 3 6 4 5 816 :=
  floor4_step 3 6 4 5 816 0 580 629 634 646 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_4_5) (fun _ => v3_6_3_5) (fun _ => v3_6_4_4) (fun _ => v2_7_4_5) (by decide)
theorem v3_6_5_4 : Floor4 α 3 6 5 4 816 :=
  floor4_step 3 6 5 4 816 0 580 634 629 646 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_5_4) (fun _ => v3_6_4_4) (fun _ => v3_6_5_3) (fun _ => v2_7_5_4) (by decide)
theorem v3_6_6_3 : Floor4 α 3 6 6 3 809 :=
  floor4_step 3 6 6 3 809 0 575 629 622 641 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_6_3) (fun _ => v3_6_5_3) (fun _ => v3_6_6_2) (fun _ => v2_7_6_3) (by decide)
theorem v3_6_7_2 : Floor4 α 3 6 7 2 808 :=
  floor4_step 3 6 7 2 808 0 575 622 634 642 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_7_2) (fun _ => v3_6_6_2) (fun _ => v3_6_7_1) (fun _ => v2_7_7_2) (by decide)
theorem v3_6_8_1 : Floor4 α 3 6 8 1 841 :=
  floor4_step 3 6 8 1 841 0 606 634 713 672 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_8_1) (fun _ => v3_6_7_1) (fun _ => v3_6_8_0) (fun _ => v2_7_8_1) (by decide)
theorem v3_6_9_0 : Floor4 α 3 6 9 0 959 :=
  floor4_step 3 6 9 0 959 0 713 713 0 774 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_5_9_0) (fun _ => v3_6_8_0) (fun _ => floor_zero _) (fun _ => v2_7_9_0) (by decide)
theorem v4_5_0_8 : Floor4 α 4 5 0 8 887 :=
  floor4_step 4 5 0 8 887 0 652 0 652 713 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_8) (fun _ => floor_zero _) (fun _ => v4_5_0_7) (fun _ => v3_6_0_8) (by decide)
theorem v4_5_1_7 : Floor4 α 4 5 1 7 797 :=
  floor4_step 4 5 1 7 797 0 569 652 597 634 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_1_7) (fun _ => v4_5_0_7) (fun _ => v4_5_1_6) (fun _ => v3_6_1_7) (by decide)
theorem v4_5_2_6 : Floor4 α 4 5 2 6 784 :=
  floor4_step 4 5 2 6 784 0 556 597 597 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_2_6) (fun _ => v4_5_1_6) (fun _ => v4_5_2_5) (fun _ => v3_6_2_6) (by decide)
theorem v4_5_3_5 : Floor4 α 4 5 3 5 793 :=
  floor4_step 4 5 3 5 793 0 564 597 607 629 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_3_5) (fun _ => v4_5_2_5) (fun _ => v4_5_3_4) (fun _ => v3_6_3_5) (by decide)
theorem v4_5_4_4 : Floor4 α 4 5 4 4 798 :=
  floor4_step 4 5 4 4 798 0 568 607 607 634 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_4_4) (fun _ => v4_5_3_4) (fun _ => v4_5_4_3) (fun _ => v3_6_4_4) (by decide)
theorem v4_5_5_3 : Floor4 α 4 5 5 3 793 :=
  floor4_step 4 5 5 3 793 0 564 607 597 629 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_5_3) (fun _ => v4_5_4_3) (fun _ => v4_5_5_2) (fun _ => v3_6_5_3) (by decide)
theorem v4_5_6_2 : Floor4 α 4 5 6 2 784 :=
  floor4_step 4 5 6 2 784 0 556 597 597 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_6_2) (fun _ => v4_5_5_2) (fun _ => v4_5_6_1) (fun _ => v3_6_6_2) (by decide)
theorem v4_5_7_1 : Floor4 α 4 5 7 1 797 :=
  floor4_step 4 5 7 1 797 0 569 597 652 634 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_7_1) (fun _ => v4_5_6_1) (fun _ => v4_5_7_0) (fun _ => v3_6_7_1) (by decide)
theorem v4_5_8_0 : Floor4 α 4 5 8 0 887 :=
  floor4_step 4 5 8 0 887 0 652 652 0 713 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_8_0) (fun _ => v4_5_7_0) (fun _ => floor_zero _) (fun _ => v3_6_8_0) (by decide)
theorem v4_6_0_7 : Floor4 α 4 6 0 7 887 :=
  floor4_step 4 6 0 7 887 0 652 0 652 713 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_0_7) (fun _ => floor_zero _) (fun _ => v4_6_0_6) (fun _ => v3_7_0_7) (by decide)
theorem v4_6_1_6 : Floor4 α 4 6 1 6 827 :=
  floor4_step 4 6 1 6 827 0 597 652 619 660 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_1_6) (fun _ => v4_6_0_6) (fun _ => v4_6_1_5) (fun _ => v3_7_1_6) (by decide)
theorem v4_6_2_5 : Floor4 α 4 6 2 5 829 :=
  floor4_step 4 6 2 5 829 0 597 619 628 662 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_2_5) (fun _ => v4_6_1_5) (fun _ => v4_6_2_4) (fun _ => v3_7_2_5) (by decide)
theorem v4_6_3_4 : Floor4 α 4 6 3 4 840 :=
  floor4_step 4 6 3 4 840 0 607 628 634 671 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_3_4) (fun _ => v4_6_2_4) (fun _ => v4_6_3_3) (fun _ => v3_7_3_4) (by decide)
theorem v4_6_4_3 : Floor4 α 4 6 4 3 840 :=
  floor4_step 4 6 4 3 840 0 607 634 628 671 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_4_3) (fun _ => v4_6_3_3) (fun _ => v4_6_4_2) (fun _ => v3_7_4_3) (by decide)
theorem v4_6_5_2 : Floor4 α 4 6 5 2 829 :=
  floor4_step 4 6 5 2 829 0 597 628 619 662 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_5_2) (fun _ => v4_6_4_2) (fun _ => v4_6_5_1) (fun _ => v3_7_5_2) (by decide)
theorem v4_6_6_1 : Floor4 α 4 6 6 1 827 :=
  floor4_step 4 6 6 1 827 0 597 619 652 660 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_6_1) (fun _ => v4_6_5_1) (fun _ => v4_6_6_0) (fun _ => v3_7_6_1) (by decide)
theorem v4_6_7_0 : Floor4 α 4 6 7 0 887 :=
  floor4_step 4 6 7 0 887 0 652 652 0 713 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_5_7_0) (fun _ => v4_6_6_0) (fun _ => floor_zero _) (fun _ => v3_7_7_0) (by decide)
theorem v5_5_0_6 : Floor4 α 5 5 0 6 814 :=
  floor4_step 5 5 0 6 814 0 590 0 590 652 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_0_6) (fun _ => floor_zero _) (fun _ => v5_5_0_5) (fun _ => v4_6_0_6) (by decide)
theorem v5_5_1_5 : Floor4 α 5 5 1 5 778 :=
  floor4_step 5 5 1 5 778 0 557 590 574 619 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_1_5) (fun _ => v5_5_0_5) (fun _ => v5_5_1_4) (fun _ => v4_6_1_5) (by decide)
theorem v5_5_2_4 : Floor4 α 5 5 2 4 787 :=
  floor4_step 5 5 2 4 787 0 565 574 583 628 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_2_4) (fun _ => v5_5_1_4) (fun _ => v5_5_2_3) (fun _ => v4_6_2_4) (by decide)
theorem v5_5_3_3 : Floor4 α 5 5 3 3 794 :=
  floor4_step 5 5 3 3 794 0 571 583 583 634 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_3_3) (fun _ => v5_5_2_3) (fun _ => v5_5_3_2) (fun _ => v4_6_3_3) (by decide)
theorem v5_5_4_2 : Floor4 α 5 5 4 2 787 :=
  floor4_step 5 5 4 2 787 0 565 583 574 628 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_4_2) (fun _ => v5_5_3_2) (fun _ => v5_5_4_1) (fun _ => v4_6_4_2) (by decide)
theorem v5_5_5_1 : Floor4 α 5 5 5 1 778 :=
  floor4_step 5 5 5 1 778 0 557 574 590 619 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_5_1) (fun _ => v5_5_4_1) (fun _ => v5_5_5_0) (fun _ => v4_6_5_1) (by decide)
theorem v5_5_6_0 : Floor4 α 5 5 6 0 814 :=
  floor4_step 5 5 6 0 814 0 590 590 0 652 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_6_0) (fun _ => v5_5_5_0) (fun _ => floor_zero _) (fun _ => v4_6_6_0) (by decide)
theorem v5_6_0_5 : Floor4 α 5 6 0 5 814 :=
  floor4_step 5 6 0 5 814 0 590 0 590 652 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_0_5) (fun _ => floor_zero _) (fun _ => v5_6_0_4) (fun _ => v4_7_0_5) (by decide)
theorem v5_6_1_4 : Floor4 α 5 6 1 4 796 :=
  floor4_step 5 6 1 4 796 0 574 590 585 636 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_1_4) (fun _ => v5_6_0_4) (fun _ => v5_6_1_3) (fun _ => v4_7_1_4) (by decide)
theorem v5_6_2_3 : Floor4 α 5 6 2 3 807 :=
  floor4_step 5 6 2 3 807 0 583 585 590 646 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_2_3) (fun _ => v5_6_1_3) (fun _ => v5_6_2_2) (fun _ => v4_7_2_3) (by decide)
theorem v5_6_3_2 : Floor4 α 5 6 3 2 807 :=
  floor4_step 5 6 3 2 807 0 583 590 585 646 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_3_2) (fun _ => v5_6_2_2) (fun _ => v5_6_3_1) (fun _ => v4_7_3_2) (by decide)
theorem v5_6_4_1 : Floor4 α 5 6 4 1 796 :=
  floor4_step 5 6 4 1 796 0 574 585 590 636 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_4_1) (fun _ => v5_6_3_1) (fun _ => v5_6_4_0) (fun _ => v4_7_4_1) (by decide)
theorem v5_6_5_0 : Floor4 α 5 6 5 0 814 :=
  floor4_step 5 6 5 0 814 0 590 590 0 652 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_5_5_0) (fun _ => v5_6_4_0) (fun _ => floor_zero _) (fun _ => v4_7_5_0) (by decide)
theorem v6_5_0_4 : Floor4 α 6 5 0 4 741 :=
  floor4_step 6 5 0 4 741 0 529 0 529 590 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_0_4) (fun _ => floor_zero _) (fun _ => v6_5_0_3) (fun _ => v5_6_0_4) (by decide)
theorem v6_5_1_3 : Floor4 α 6 5 1 3 735 :=
  floor4_step 6 5 1 3 735 0 524 529 529 585 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_1_3) (fun _ => v6_5_0_3) (fun _ => v6_5_1_2) (fun _ => v5_6_1_3) (by decide)
theorem v6_5_2_2 : Floor4 α 6 5 2 2 741 :=
  floor4_step 6 5 2 2 741 0 529 529 529 590 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_2_2) (fun _ => v6_5_1_2) (fun _ => v6_5_2_1) (fun _ => v5_6_2_2) (by decide)
theorem v6_5_3_1 : Floor4 α 6 5 3 1 735 :=
  floor4_step 6 5 3 1 735 0 524 529 529 585 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_3_1) (fun _ => v6_5_2_1) (fun _ => v6_5_3_0) (fun _ => v5_6_3_1) (by decide)
theorem v6_5_4_0 : Floor4 α 6 5 4 0 741 :=
  floor4_step 6 5 4 0 741 0 529 529 0 590 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_4_0) (fun _ => v6_5_3_0) (fun _ => floor_zero _) (fun _ => v5_6_4_0) (by decide)
theorem v6_6_0_3 : Floor4 α 6 6 0 3 741 :=
  floor4_step 6 6 0 3 741 0 529 0 529 590 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_0_3) (fun _ => floor_zero _) (fun _ => v6_6_0_2) (fun _ => v5_7_0_3) (by decide)
theorem v6_6_1_2 : Floor4 α 6 6 1 2 741 :=
  floor4_step 6 6 1 2 741 0 529 529 529 590 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_1_2) (fun _ => v6_6_0_2) (fun _ => v6_6_1_1) (fun _ => v5_7_1_2) (by decide)
theorem v6_6_2_1 : Floor4 α 6 6 2 1 741 :=
  floor4_step 6 6 2 1 741 0 529 529 529 590 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_2_1) (fun _ => v6_6_1_1) (fun _ => v6_6_2_0) (fun _ => v5_7_2_1) (by decide)
theorem v6_6_3_0 : Floor4 α 6 6 3 0 741 :=
  floor4_step 6 6 3 0 741 0 529 529 0 590 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_5_3_0) (fun _ => v6_6_2_0) (fun _ => floor_zero _) (fun _ => v5_7_3_0) (by decide)
theorem v7_5_0_2 : Floor4 α 7 5 0 2 669 :=
  floor4_step 7 5 0 2 669 0 469 0 469 529 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_0_2) (fun _ => floor_zero _) (fun _ => v7_5_0_1) (fun _ => v6_6_0_2) (by decide)
theorem v7_5_1_1 : Floor4 α 7 5 1 1 669 :=
  floor4_step 7 5 1 1 669 0 469 469 469 529 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_1_1) (fun _ => v7_5_0_1) (fun _ => v7_5_1_0) (fun _ => v6_6_1_1) (by decide)
theorem v7_5_2_0 : Floor4 α 7 5 2 0 669 :=
  floor4_step 7 5 2 0 669 0 469 469 0 529 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_2_0) (fun _ => v7_5_1_0) (fun _ => floor_zero _) (fun _ => v6_6_2_0) (by decide)
theorem v7_6_0_1 : Floor4 α 7 6 0 1 669 :=
  floor4_step 7 6 0 1 669 0 469 0 469 529 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_0_1) (fun _ => floor_zero _) (fun _ => v7_6_0_0) (fun _ => v6_7_0_1) (by decide)
theorem v7_6_1_0 : Floor4 α 7 6 1 0 669 :=
  floor4_step 7 6 1 0 669 0 469 469 0 529 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_5_1_0) (fun _ => v7_6_0_0) (fun _ => floor_zero _) (fun _ => v6_7_1_0) (by decide)
theorem v8_5_0_0 : Floor4 α 8 5 0 0 598 :=
  floor4_step 8 5 0 0 598 0 412 0 0 469 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_4_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_6_0_0) (by decide)
end SharpHyperbola.Mixed
