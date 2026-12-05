import SevenMixedTable25M19
/-! Integer witnesses for repeated marked-label deletion. -/
namespace SharpHyperbola.Mixed
variable {α : Type*} [DecidableEq α]
theorem v0_0_0_20 : Floor4 α 0 0 0 20 904 :=
  floor4_step 0 0 0 20 904 0 0 0 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_19) (fun _ => floor_zero _) (by decide)
theorem v0_0_1_19 : Floor4 α 0 0 1 19 678 :=
  floor4_step 0 0 1 19 678 0 0 678 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_0_19) (fun _ => v0_0_1_18) (fun _ => floor_zero _) (by decide)
theorem v0_0_2_18 : Floor4 α 0 0 2 18 553 :=
  floor4_step 0 0 2 18 553 0 0 499 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_1_18) (fun _ => v0_0_2_17) (fun _ => floor_zero _) (by decide)
theorem v0_0_3_17 : Floor4 α 0 0 3 17 483 :=
  floor4_step 0 0 3 17 483 0 0 405 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_2_17) (fun _ => v0_0_3_16) (fun _ => floor_zero _) (by decide)
theorem v0_0_4_16 : Floor4 α 0 0 4 16 443 :=
  floor4_step 0 0 4 16 443 0 0 354 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_3_16) (fun _ => v0_0_4_15) (fun _ => floor_zero _) (by decide)
theorem v0_0_5_15 : Floor4 α 0 0 5 15 419 :=
  floor4_step 0 0 5 15 419 0 0 326 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_4_15) (fun _ => v0_0_5_14) (fun _ => floor_zero _) (by decide)
theorem v0_0_6_14 : Floor4 α 0 0 6 14 404 :=
  floor4_step 0 0 6 14 404 0 0 310 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_5_14) (fun _ => v0_0_6_13) (fun _ => floor_zero _) (by decide)
theorem v0_0_7_13 : Floor4 α 0 0 7 13 395 :=
  floor4_step 0 0 7 13 395 0 0 299 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_6_13) (fun _ => v0_0_7_12) (fun _ => floor_zero _) (by decide)
theorem v0_0_8_12 : Floor4 α 0 0 8 12 390 :=
  floor4_step 0 0 8 12 390 0 0 294 291 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_7_12) (fun _ => v0_0_8_11) (fun _ => floor_zero _) (by decide)
theorem v0_0_9_11 : Floor4 α 0 0 9 11 387 :=
  floor4_step 0 0 9 11 387 0 0 291 289 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_8_11) (fun _ => v0_0_9_10) (fun _ => floor_zero _) (by decide)
theorem v0_0_10_10 : Floor4 α 0 0 10 10 386 :=
  floor4_step 0 0 10 10 386 0 0 289 289 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_9_10) (fun _ => v0_0_10_9) (fun _ => floor_zero _) (by decide)
theorem v0_0_11_9 : Floor4 α 0 0 11 9 387 :=
  floor4_step 0 0 11 9 387 0 0 289 291 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_10_9) (fun _ => v0_0_11_8) (fun _ => floor_zero _) (by decide)
theorem v0_0_12_8 : Floor4 α 0 0 12 8 390 :=
  floor4_step 0 0 12 8 390 0 0 291 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_11_8) (fun _ => v0_0_12_7) (fun _ => floor_zero _) (by decide)
theorem v0_0_13_7 : Floor4 α 0 0 13 7 395 :=
  floor4_step 0 0 13 7 395 0 0 294 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_12_7) (fun _ => v0_0_13_6) (fun _ => floor_zero _) (by decide)
theorem v0_0_14_6 : Floor4 α 0 0 14 6 404 :=
  floor4_step 0 0 14 6 404 0 0 299 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_13_6) (fun _ => v0_0_14_5) (fun _ => floor_zero _) (by decide)
theorem v0_0_15_5 : Floor4 α 0 0 15 5 419 :=
  floor4_step 0 0 15 5 419 0 0 310 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_14_5) (fun _ => v0_0_15_4) (fun _ => floor_zero _) (by decide)
theorem v0_0_16_4 : Floor4 α 0 0 16 4 443 :=
  floor4_step 0 0 16 4 443 0 0 326 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_15_4) (fun _ => v0_0_16_3) (fun _ => floor_zero _) (by decide)
theorem v0_0_17_3 : Floor4 α 0 0 17 3 483 :=
  floor4_step 0 0 17 3 483 0 0 354 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_16_3) (fun _ => v0_0_17_2) (fun _ => floor_zero _) (by decide)
theorem v0_0_18_2 : Floor4 α 0 0 18 2 553 :=
  floor4_step 0 0 18 2 553 0 0 405 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_17_2) (fun _ => v0_0_18_1) (fun _ => floor_zero _) (by decide)
theorem v0_0_19_1 : Floor4 α 0 0 19 1 678 :=
  floor4_step 0 0 19 1 678 0 0 499 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_18_1) (fun _ => v0_0_19_0) (fun _ => floor_zero _) (by decide)
theorem v0_0_20_0 : Floor4 α 0 0 20 0 904 :=
  floor4_step 0 0 20 0 904 0 0 678 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v0_0_19_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_1_0_19 : Floor4 α 0 1 0 19 904 :=
  floor4_step 0 1 0 19 904 0 678 0 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_0_19) (fun _ => floor_zero _) (fun _ => v0_1_0_18) (fun _ => floor_zero _) (by decide)
theorem v0_1_1_18 : Floor4 α 0 1 1 18 678 :=
  floor4_step 0 1 1 18 678 0 499 678 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_1_18) (fun _ => v0_1_0_18) (fun _ => v0_1_1_17) (fun _ => floor_zero _) (by decide)
theorem v0_1_2_17 : Floor4 α 0 1 2 17 553 :=
  floor4_step 0 1 2 17 553 0 405 499 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_2_17) (fun _ => v0_1_1_17) (fun _ => v0_1_2_16) (fun _ => floor_zero _) (by decide)
theorem v0_1_3_16 : Floor4 α 0 1 3 16 483 :=
  floor4_step 0 1 3 16 483 0 354 405 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_3_16) (fun _ => v0_1_2_16) (fun _ => v0_1_3_15) (fun _ => floor_zero _) (by decide)
theorem v0_1_4_15 : Floor4 α 0 1 4 15 443 :=
  floor4_step 0 1 4 15 443 0 326 354 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_4_15) (fun _ => v0_1_3_15) (fun _ => v0_1_4_14) (fun _ => floor_zero _) (by decide)
theorem v0_1_5_14 : Floor4 α 0 1 5 14 419 :=
  floor4_step 0 1 5 14 419 0 310 326 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_5_14) (fun _ => v0_1_4_14) (fun _ => v0_1_5_13) (fun _ => floor_zero _) (by decide)
theorem v0_1_6_13 : Floor4 α 0 1 6 13 404 :=
  floor4_step 0 1 6 13 404 0 299 310 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_6_13) (fun _ => v0_1_5_13) (fun _ => v0_1_6_12) (fun _ => floor_zero _) (by decide)
theorem v0_1_7_12 : Floor4 α 0 1 7 12 395 :=
  floor4_step 0 1 7 12 395 0 294 299 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_7_12) (fun _ => v0_1_6_12) (fun _ => v0_1_7_11) (fun _ => floor_zero _) (by decide)
theorem v0_1_8_11 : Floor4 α 0 1 8 11 390 :=
  floor4_step 0 1 8 11 390 0 291 294 291 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_8_11) (fun _ => v0_1_7_11) (fun _ => v0_1_8_10) (fun _ => floor_zero _) (by decide)
theorem v0_1_9_10 : Floor4 α 0 1 9 10 387 :=
  floor4_step 0 1 9 10 387 0 289 291 289 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_9_10) (fun _ => v0_1_8_10) (fun _ => v0_1_9_9) (fun _ => floor_zero _) (by decide)
theorem v0_1_10_9 : Floor4 α 0 1 10 9 387 :=
  floor4_step 0 1 10 9 387 0 289 289 291 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_10_9) (fun _ => v0_1_9_9) (fun _ => v0_1_10_8) (fun _ => floor_zero _) (by decide)
theorem v0_1_11_8 : Floor4 α 0 1 11 8 390 :=
  floor4_step 0 1 11 8 390 0 291 291 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_11_8) (fun _ => v0_1_10_8) (fun _ => v0_1_11_7) (fun _ => floor_zero _) (by decide)
theorem v0_1_12_7 : Floor4 α 0 1 12 7 395 :=
  floor4_step 0 1 12 7 395 0 294 294 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_12_7) (fun _ => v0_1_11_7) (fun _ => v0_1_12_6) (fun _ => floor_zero _) (by decide)
theorem v0_1_13_6 : Floor4 α 0 1 13 6 404 :=
  floor4_step 0 1 13 6 404 0 299 299 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_13_6) (fun _ => v0_1_12_6) (fun _ => v0_1_13_5) (fun _ => floor_zero _) (by decide)
theorem v0_1_14_5 : Floor4 α 0 1 14 5 419 :=
  floor4_step 0 1 14 5 419 0 310 310 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_14_5) (fun _ => v0_1_13_5) (fun _ => v0_1_14_4) (fun _ => floor_zero _) (by decide)
theorem v0_1_15_4 : Floor4 α 0 1 15 4 443 :=
  floor4_step 0 1 15 4 443 0 326 326 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_15_4) (fun _ => v0_1_14_4) (fun _ => v0_1_15_3) (fun _ => floor_zero _) (by decide)
theorem v0_1_16_3 : Floor4 α 0 1 16 3 483 :=
  floor4_step 0 1 16 3 483 0 354 354 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_16_3) (fun _ => v0_1_15_3) (fun _ => v0_1_16_2) (fun _ => floor_zero _) (by decide)
theorem v0_1_17_2 : Floor4 α 0 1 17 2 553 :=
  floor4_step 0 1 17 2 553 0 405 405 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_17_2) (fun _ => v0_1_16_2) (fun _ => v0_1_17_1) (fun _ => floor_zero _) (by decide)
theorem v0_1_18_1 : Floor4 α 0 1 18 1 678 :=
  floor4_step 0 1 18 1 678 0 499 499 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_18_1) (fun _ => v0_1_17_1) (fun _ => v0_1_18_0) (fun _ => floor_zero _) (by decide)
theorem v0_1_19_0 : Floor4 α 0 1 19 0 904 :=
  floor4_step 0 1 19 0 904 0 678 678 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_0_19_0) (fun _ => v0_1_18_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_2_0_18 : Floor4 α 0 2 0 18 904 :=
  floor4_step 0 2 0 18 904 0 678 0 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_0_18) (fun _ => floor_zero _) (fun _ => v0_2_0_17) (fun _ => floor_zero _) (by decide)
theorem v0_2_1_17 : Floor4 α 0 2 1 17 678 :=
  floor4_step 0 2 1 17 678 0 499 678 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_1_17) (fun _ => v0_2_0_17) (fun _ => v0_2_1_16) (fun _ => floor_zero _) (by decide)
theorem v0_2_2_16 : Floor4 α 0 2 2 16 553 :=
  floor4_step 0 2 2 16 553 0 405 499 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_2_16) (fun _ => v0_2_1_16) (fun _ => v0_2_2_15) (fun _ => floor_zero _) (by decide)
theorem v0_2_3_15 : Floor4 α 0 2 3 15 483 :=
  floor4_step 0 2 3 15 483 0 354 405 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_3_15) (fun _ => v0_2_2_15) (fun _ => v0_2_3_14) (fun _ => floor_zero _) (by decide)
theorem v0_2_4_14 : Floor4 α 0 2 4 14 443 :=
  floor4_step 0 2 4 14 443 0 326 354 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_4_14) (fun _ => v0_2_3_14) (fun _ => v0_2_4_13) (fun _ => floor_zero _) (by decide)
theorem v0_2_5_13 : Floor4 α 0 2 5 13 419 :=
  floor4_step 0 2 5 13 419 0 310 326 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_5_13) (fun _ => v0_2_4_13) (fun _ => v0_2_5_12) (fun _ => floor_zero _) (by decide)
theorem v0_2_6_12 : Floor4 α 0 2 6 12 404 :=
  floor4_step 0 2 6 12 404 0 299 310 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_6_12) (fun _ => v0_2_5_12) (fun _ => v0_2_6_11) (fun _ => floor_zero _) (by decide)
theorem v0_2_7_11 : Floor4 α 0 2 7 11 395 :=
  floor4_step 0 2 7 11 395 0 294 299 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_7_11) (fun _ => v0_2_6_11) (fun _ => v0_2_7_10) (fun _ => floor_zero _) (by decide)
theorem v0_2_8_10 : Floor4 α 0 2 8 10 390 :=
  floor4_step 0 2 8 10 390 0 291 294 291 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_8_10) (fun _ => v0_2_7_10) (fun _ => v0_2_8_9) (fun _ => floor_zero _) (by decide)
theorem v0_2_9_9 : Floor4 α 0 2 9 9 388 :=
  floor4_step 0 2 9 9 388 0 289 291 291 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_9_9) (fun _ => v0_2_8_9) (fun _ => v0_2_9_8) (fun _ => floor_zero _) (by decide)
theorem v0_2_10_8 : Floor4 α 0 2 10 8 390 :=
  floor4_step 0 2 10 8 390 0 291 291 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_10_8) (fun _ => v0_2_9_8) (fun _ => v0_2_10_7) (fun _ => floor_zero _) (by decide)
theorem v0_2_11_7 : Floor4 α 0 2 11 7 395 :=
  floor4_step 0 2 11 7 395 0 294 294 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_11_7) (fun _ => v0_2_10_7) (fun _ => v0_2_11_6) (fun _ => floor_zero _) (by decide)
theorem v0_2_12_6 : Floor4 α 0 2 12 6 404 :=
  floor4_step 0 2 12 6 404 0 299 299 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_12_6) (fun _ => v0_2_11_6) (fun _ => v0_2_12_5) (fun _ => floor_zero _) (by decide)
theorem v0_2_13_5 : Floor4 α 0 2 13 5 419 :=
  floor4_step 0 2 13 5 419 0 310 310 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_13_5) (fun _ => v0_2_12_5) (fun _ => v0_2_13_4) (fun _ => floor_zero _) (by decide)
theorem v0_2_14_4 : Floor4 α 0 2 14 4 443 :=
  floor4_step 0 2 14 4 443 0 326 326 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_14_4) (fun _ => v0_2_13_4) (fun _ => v0_2_14_3) (fun _ => floor_zero _) (by decide)
theorem v0_2_15_3 : Floor4 α 0 2 15 3 483 :=
  floor4_step 0 2 15 3 483 0 354 354 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_15_3) (fun _ => v0_2_14_3) (fun _ => v0_2_15_2) (fun _ => floor_zero _) (by decide)
theorem v0_2_16_2 : Floor4 α 0 2 16 2 553 :=
  floor4_step 0 2 16 2 553 0 405 405 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_16_2) (fun _ => v0_2_15_2) (fun _ => v0_2_16_1) (fun _ => floor_zero _) (by decide)
theorem v0_2_17_1 : Floor4 α 0 2 17 1 678 :=
  floor4_step 0 2 17 1 678 0 499 499 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_17_1) (fun _ => v0_2_16_1) (fun _ => v0_2_17_0) (fun _ => floor_zero _) (by decide)
theorem v0_2_18_0 : Floor4 α 0 2 18 0 904 :=
  floor4_step 0 2 18 0 904 0 678 678 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_1_18_0) (fun _ => v0_2_17_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_3_0_17 : Floor4 α 0 3 0 17 904 :=
  floor4_step 0 3 0 17 904 0 678 0 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_0_17) (fun _ => floor_zero _) (fun _ => v0_3_0_16) (fun _ => floor_zero _) (by decide)
theorem v0_3_1_16 : Floor4 α 0 3 1 16 678 :=
  floor4_step 0 3 1 16 678 0 499 678 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_1_16) (fun _ => v0_3_0_16) (fun _ => v0_3_1_15) (fun _ => floor_zero _) (by decide)
theorem v0_3_2_15 : Floor4 α 0 3 2 15 553 :=
  floor4_step 0 3 2 15 553 0 405 499 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_2_15) (fun _ => v0_3_1_15) (fun _ => v0_3_2_14) (fun _ => floor_zero _) (by decide)
theorem v0_3_3_14 : Floor4 α 0 3 3 14 483 :=
  floor4_step 0 3 3 14 483 0 354 405 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_3_14) (fun _ => v0_3_2_14) (fun _ => v0_3_3_13) (fun _ => floor_zero _) (by decide)
theorem v0_3_4_13 : Floor4 α 0 3 4 13 443 :=
  floor4_step 0 3 4 13 443 0 326 354 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_4_13) (fun _ => v0_3_3_13) (fun _ => v0_3_4_12) (fun _ => floor_zero _) (by decide)
theorem v0_3_5_12 : Floor4 α 0 3 5 12 419 :=
  floor4_step 0 3 5 12 419 0 310 326 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_5_12) (fun _ => v0_3_4_12) (fun _ => v0_3_5_11) (fun _ => floor_zero _) (by decide)
theorem v0_3_6_11 : Floor4 α 0 3 6 11 404 :=
  floor4_step 0 3 6 11 404 0 299 310 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_6_11) (fun _ => v0_3_5_11) (fun _ => v0_3_6_10) (fun _ => floor_zero _) (by decide)
theorem v0_3_7_10 : Floor4 α 0 3 7 10 395 :=
  floor4_step 0 3 7 10 395 0 294 299 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_7_10) (fun _ => v0_3_6_10) (fun _ => v0_3_7_9) (fun _ => floor_zero _) (by decide)
theorem v0_3_8_9 : Floor4 α 0 3 8 9 391 :=
  floor4_step 0 3 8 9 391 0 291 294 292 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_8_9) (fun _ => v0_3_7_9) (fun _ => v0_3_8_8) (fun _ => floor_zero _) (by decide)
theorem v0_3_9_8 : Floor4 α 0 3 9 8 391 :=
  floor4_step 0 3 9 8 391 0 291 292 294 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_9_8) (fun _ => v0_3_8_8) (fun _ => v0_3_9_7) (fun _ => floor_zero _) (by decide)
theorem v0_3_10_7 : Floor4 α 0 3 10 7 395 :=
  floor4_step 0 3 10 7 395 0 294 294 299 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_10_7) (fun _ => v0_3_9_7) (fun _ => v0_3_10_6) (fun _ => floor_zero _) (by decide)
theorem v0_3_11_6 : Floor4 α 0 3 11 6 404 :=
  floor4_step 0 3 11 6 404 0 299 299 310 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_11_6) (fun _ => v0_3_10_6) (fun _ => v0_3_11_5) (fun _ => floor_zero _) (by decide)
theorem v0_3_12_5 : Floor4 α 0 3 12 5 419 :=
  floor4_step 0 3 12 5 419 0 310 310 326 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_12_5) (fun _ => v0_3_11_5) (fun _ => v0_3_12_4) (fun _ => floor_zero _) (by decide)
theorem v0_3_13_4 : Floor4 α 0 3 13 4 443 :=
  floor4_step 0 3 13 4 443 0 326 326 354 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_13_4) (fun _ => v0_3_12_4) (fun _ => v0_3_13_3) (fun _ => floor_zero _) (by decide)
theorem v0_3_14_3 : Floor4 α 0 3 14 3 483 :=
  floor4_step 0 3 14 3 483 0 354 354 405 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_14_3) (fun _ => v0_3_13_3) (fun _ => v0_3_14_2) (fun _ => floor_zero _) (by decide)
theorem v0_3_15_2 : Floor4 α 0 3 15 2 553 :=
  floor4_step 0 3 15 2 553 0 405 405 499 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_15_2) (fun _ => v0_3_14_2) (fun _ => v0_3_15_1) (fun _ => floor_zero _) (by decide)
theorem v0_3_16_1 : Floor4 α 0 3 16 1 678 :=
  floor4_step 0 3 16 1 678 0 499 499 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_16_1) (fun _ => v0_3_15_1) (fun _ => v0_3_16_0) (fun _ => floor_zero _) (by decide)
theorem v0_3_17_0 : Floor4 α 0 3 17 0 904 :=
  floor4_step 0 3 17 0 904 0 678 678 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_2_17_0) (fun _ => v0_3_16_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_4_0_16 : Floor4 α 0 4 0 16 904 :=
  floor4_step 0 4 0 16 904 0 678 0 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_0_16) (fun _ => floor_zero _) (fun _ => v0_4_0_15) (fun _ => floor_zero _) (by decide)
theorem v0_4_1_15 : Floor4 α 0 4 1 15 679 :=
  floor4_step 0 4 1 15 679 0 499 678 500 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_1_15) (fun _ => v0_4_0_15) (fun _ => v0_4_1_14) (fun _ => floor_zero _) (by decide)
theorem v0_4_2_14 : Floor4 α 0 4 2 14 555 :=
  floor4_step 0 4 2 14 555 0 405 500 407 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_2_14) (fun _ => v0_4_1_14) (fun _ => v0_4_2_13) (fun _ => floor_zero _) (by decide)
theorem v0_4_3_13 : Floor4 α 0 4 3 13 486 :=
  floor4_step 0 4 3 13 486 0 354 407 357 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_3_13) (fun _ => v0_4_2_13) (fun _ => v0_4_3_12) (fun _ => floor_zero _) (by decide)
theorem v0_4_4_12 : Floor4 α 0 4 4 12 447 :=
  floor4_step 0 4 4 12 447 0 326 357 330 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_4_12) (fun _ => v0_4_3_12) (fun _ => v0_4_4_11) (fun _ => floor_zero _) (by decide)
theorem v0_4_5_11 : Floor4 α 0 4 5 11 424 :=
  floor4_step 0 4 5 11 424 0 310 330 315 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_5_11) (fun _ => v0_4_4_11) (fun _ => v0_4_5_10) (fun _ => floor_zero _) (by decide)
theorem v0_4_6_10 : Floor4 α 0 4 6 10 410 :=
  floor4_step 0 4 6 10 410 0 299 315 305 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_6_10) (fun _ => v0_4_5_10) (fun _ => v0_4_6_9) (fun _ => floor_zero _) (by decide)
theorem v0_4_7_9 : Floor4 α 0 4 7 9 402 :=
  floor4_step 0 4 7 9 402 0 294 305 301 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_7_9) (fun _ => v0_4_6_9) (fun _ => v0_4_7_8) (fun _ => floor_zero _) (by decide)
theorem v0_4_8_8 : Floor4 α 0 4 8 8 399 :=
  floor4_step 0 4 8 8 399 0 292 301 301 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_8_8) (fun _ => v0_4_7_8) (fun _ => v0_4_8_7) (fun _ => floor_zero _) (by decide)
theorem v0_4_9_7 : Floor4 α 0 4 9 7 402 :=
  floor4_step 0 4 9 7 402 0 294 301 305 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_9_7) (fun _ => v0_4_8_7) (fun _ => v0_4_9_6) (fun _ => floor_zero _) (by decide)
theorem v0_4_10_6 : Floor4 α 0 4 10 6 410 :=
  floor4_step 0 4 10 6 410 0 299 305 315 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_10_6) (fun _ => v0_4_9_6) (fun _ => v0_4_10_5) (fun _ => floor_zero _) (by decide)
theorem v0_4_11_5 : Floor4 α 0 4 11 5 424 :=
  floor4_step 0 4 11 5 424 0 310 315 330 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_11_5) (fun _ => v0_4_10_5) (fun _ => v0_4_11_4) (fun _ => floor_zero _) (by decide)
theorem v0_4_12_4 : Floor4 α 0 4 12 4 447 :=
  floor4_step 0 4 12 4 447 0 326 330 357 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_12_4) (fun _ => v0_4_11_4) (fun _ => v0_4_12_3) (fun _ => floor_zero _) (by decide)
theorem v0_4_13_3 : Floor4 α 0 4 13 3 486 :=
  floor4_step 0 4 13 3 486 0 354 357 407 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_13_3) (fun _ => v0_4_12_3) (fun _ => v0_4_13_2) (fun _ => floor_zero _) (by decide)
theorem v0_4_14_2 : Floor4 α 0 4 14 2 555 :=
  floor4_step 0 4 14 2 555 0 405 407 500 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_14_2) (fun _ => v0_4_13_2) (fun _ => v0_4_14_1) (fun _ => floor_zero _) (by decide)
theorem v0_4_15_1 : Floor4 α 0 4 15 1 679 :=
  floor4_step 0 4 15 1 679 0 499 500 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_15_1) (fun _ => v0_4_14_1) (fun _ => v0_4_15_0) (fun _ => floor_zero _) (by decide)
theorem v0_4_16_0 : Floor4 α 0 4 16 0 904 :=
  floor4_step 0 4 16 0 904 0 678 678 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_3_16_0) (fun _ => v0_4_15_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v0_5_0_15 : Floor4 α 0 5 0 15 904 :=
  floor4_step 0 5 0 15 904 0 678 0 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_0_15) (fun _ => floor_zero _) (fun _ => v0_5_0_14) (fun _ => floor_zero _) (by decide)
theorem v0_5_1_14 : Floor4 α 0 5 1 14 683 :=
  floor4_step 0 5 1 14 683 0 500 678 504 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_1_14) (fun _ => v0_5_0_14) (fun _ => v0_5_1_13) (fun _ => floor_zero _) (by decide)
theorem v0_5_2_13 : Floor4 α 0 5 2 13 563 :=
  floor4_step 0 5 2 13 563 0 407 504 415 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_2_13) (fun _ => v0_5_1_13) (fun _ => v0_5_2_12) (fun _ => floor_zero _) (by decide)
theorem v0_5_3_12 : Floor4 α 0 5 3 12 497 :=
  floor4_step 0 5 3 12 497 0 357 415 368 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_3_12) (fun _ => v0_5_2_12) (fun _ => v0_5_3_11) (fun _ => floor_zero _) (by decide)
theorem v0_5_4_11 : Floor4 α 0 5 4 11 460 :=
  floor4_step 0 5 4 11 460 0 330 368 343 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_4_11) (fun _ => v0_5_3_11) (fun _ => v0_5_4_10) (fun _ => floor_zero _) (by decide)
theorem v0_5_5_10 : Floor4 α 0 5 5 10 439 :=
  floor4_step 0 5 5 10 439 0 315 343 329 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_5_10) (fun _ => v0_5_4_10) (fun _ => v0_5_5_9) (fun _ => floor_zero _) (by decide)
theorem v0_5_6_9 : Floor4 α 0 5 6 9 428 :=
  floor4_step 0 5 6 9 428 0 305 329 323 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_6_9) (fun _ => v0_5_5_9) (fun _ => v0_5_6_8) (fun _ => floor_zero _) (by decide)
theorem v0_5_7_8 : Floor4 α 0 5 7 8 423 :=
  floor4_step 0 5 7 8 423 0 301 323 321 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_7_8) (fun _ => v0_5_6_8) (fun _ => v0_5_7_7) (fun _ => floor_zero _) (by decide)
theorem v0_5_8_7 : Floor4 α 0 5 8 7 423 :=
  floor4_step 0 5 8 7 423 0 301 321 323 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_8_7) (fun _ => v0_5_7_7) (fun _ => v0_5_8_6) (fun _ => floor_zero _) (by decide)
theorem v0_5_9_6 : Floor4 α 0 5 9 6 428 :=
  floor4_step 0 5 9 6 428 0 305 323 329 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_9_6) (fun _ => v0_5_8_6) (fun _ => v0_5_9_5) (fun _ => floor_zero _) (by decide)
theorem v0_5_10_5 : Floor4 α 0 5 10 5 439 :=
  floor4_step 0 5 10 5 439 0 315 329 343 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_10_5) (fun _ => v0_5_9_5) (fun _ => v0_5_10_4) (fun _ => floor_zero _) (by decide)
theorem v0_5_11_4 : Floor4 α 0 5 11 4 460 :=
  floor4_step 0 5 11 4 460 0 330 343 368 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_11_4) (fun _ => v0_5_10_4) (fun _ => v0_5_11_3) (fun _ => floor_zero _) (by decide)
theorem v0_5_12_3 : Floor4 α 0 5 12 3 497 :=
  floor4_step 0 5 12 3 497 0 357 368 415 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_12_3) (fun _ => v0_5_11_3) (fun _ => v0_5_12_2) (fun _ => floor_zero _) (by decide)
theorem v0_5_13_2 : Floor4 α 0 5 13 2 563 :=
  floor4_step 0 5 13 2 563 0 407 415 504 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_13_2) (fun _ => v0_5_12_2) (fun _ => v0_5_13_1) (fun _ => floor_zero _) (by decide)
theorem v0_5_14_1 : Floor4 α 0 5 14 1 683 :=
  floor4_step 0 5 14 1 683 0 500 504 678 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_14_1) (fun _ => v0_5_13_1) (fun _ => v0_5_14_0) (fun _ => floor_zero _) (by decide)
theorem v0_5_15_0 : Floor4 α 0 5 15 0 904 :=
  floor4_step 0 5 15 0 904 0 678 678 0 0 (by decide)
    (fun _ => floor_zero _) (fun _ => v0_4_15_0) (fun _ => v0_5_14_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
theorem v1_0_0_18 : Floor4 α 1 0 0 18 837 :=
  floor4_step 1 0 0 18 837 0 0 0 622 678 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_17) (fun _ => v0_1_0_18) (by decide)
theorem v1_0_1_17 : Floor4 α 1 0 1 17 622 :=
  floor4_step 1 0 1 17 622 0 0 622 453 499 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_0_17) (fun _ => v1_0_1_16) (fun _ => v0_1_1_17) (by decide)
theorem v1_0_2_16 : Floor4 α 1 0 2 16 504 :=
  floor4_step 1 0 2 16 504 0 0 453 365 405 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_1_16) (fun _ => v1_0_2_15) (fun _ => v0_1_2_16) (by decide)
theorem v1_0_3_15 : Floor4 α 1 0 3 15 438 :=
  floor4_step 1 0 3 15 438 0 0 365 317 354 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_2_15) (fun _ => v1_0_3_14) (fun _ => v0_1_3_15) (by decide)
theorem v1_0_4_14 : Floor4 α 1 0 4 14 400 :=
  floor4_step 1 0 4 14 400 0 0 317 291 326 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_3_14) (fun _ => v1_0_4_13) (fun _ => v0_1_4_14) (by decide)
theorem v1_0_5_13 : Floor4 α 1 0 5 13 377 :=
  floor4_step 1 0 5 13 377 0 0 291 275 310 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_4_13) (fun _ => v1_0_5_12) (fun _ => v0_1_5_13) (by decide)
theorem v1_0_6_12 : Floor4 α 1 0 6 12 363 :=
  floor4_step 1 0 6 12 363 0 0 275 266 299 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_5_12) (fun _ => v1_0_6_11) (fun _ => v0_1_6_12) (by decide)
theorem v1_0_7_11 : Floor4 α 1 0 7 11 355 :=
  floor4_step 1 0 7 11 355 0 0 266 261 294 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_6_11) (fun _ => v1_0_7_10) (fun _ => v0_1_7_11) (by decide)
theorem v1_0_8_10 : Floor4 α 1 0 8 10 351 :=
  floor4_step 1 0 8 10 351 0 0 261 259 291 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_7_10) (fun _ => v1_0_8_9) (fun _ => v0_1_8_10) (by decide)
theorem v1_0_9_9 : Floor4 α 1 0 9 9 350 :=
  floor4_step 1 0 9 9 350 0 0 259 259 289 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_8_9) (fun _ => v1_0_9_8) (fun _ => v0_1_9_9) (by decide)
theorem v1_0_10_8 : Floor4 α 1 0 10 8 351 :=
  floor4_step 1 0 10 8 351 0 0 259 261 291 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_9_8) (fun _ => v1_0_10_7) (fun _ => v0_1_10_8) (by decide)
theorem v1_0_11_7 : Floor4 α 1 0 11 7 355 :=
  floor4_step 1 0 11 7 355 0 0 261 266 294 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_10_7) (fun _ => v1_0_11_6) (fun _ => v0_1_11_7) (by decide)
theorem v1_0_12_6 : Floor4 α 1 0 12 6 363 :=
  floor4_step 1 0 12 6 363 0 0 266 275 299 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_11_6) (fun _ => v1_0_12_5) (fun _ => v0_1_12_6) (by decide)
theorem v1_0_13_5 : Floor4 α 1 0 13 5 377 :=
  floor4_step 1 0 13 5 377 0 0 275 291 310 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_12_5) (fun _ => v1_0_13_4) (fun _ => v0_1_13_5) (by decide)
theorem v1_0_14_4 : Floor4 α 1 0 14 4 400 :=
  floor4_step 1 0 14 4 400 0 0 291 317 326 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_13_4) (fun _ => v1_0_14_3) (fun _ => v0_1_14_4) (by decide)
theorem v1_0_15_3 : Floor4 α 1 0 15 3 438 :=
  floor4_step 1 0 15 3 438 0 0 317 365 354 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_14_3) (fun _ => v1_0_15_2) (fun _ => v0_1_15_3) (by decide)
theorem v1_0_16_2 : Floor4 α 1 0 16 2 504 :=
  floor4_step 1 0 16 2 504 0 0 365 453 405 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_15_2) (fun _ => v1_0_16_1) (fun _ => v0_1_16_2) (by decide)
theorem v1_0_17_1 : Floor4 α 1 0 17 1 622 :=
  floor4_step 1 0 17 1 622 0 0 453 622 499 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_16_1) (fun _ => v1_0_17_0) (fun _ => v0_1_17_1) (by decide)
theorem v1_0_18_0 : Floor4 α 1 0 18 0 837 :=
  floor4_step 1 0 18 0 837 0 0 622 0 678 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v1_0_17_0) (fun _ => floor_zero _) (fun _ => v0_1_18_0) (by decide)
theorem v1_1_0_17 : Floor4 α 1 1 0 17 837 :=
  floor4_step 1 1 0 17 837 0 622 0 622 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_0_17) (fun _ => floor_zero _) (fun _ => v1_1_0_16) (fun _ => v0_2_0_17) (by decide)
theorem v1_1_1_16 : Floor4 α 1 1 1 16 622 :=
  floor4_step 1 1 1 16 622 0 453 622 453 499 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_1_16) (fun _ => v1_1_0_16) (fun _ => v1_1_1_15) (fun _ => v0_2_1_16) (by decide)
theorem v1_1_2_15 : Floor4 α 1 1 2 15 504 :=
  floor4_step 1 1 2 15 504 0 365 453 365 405 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_2_15) (fun _ => v1_1_1_15) (fun _ => v1_1_2_14) (fun _ => v0_2_2_15) (by decide)
theorem v1_1_3_14 : Floor4 α 1 1 3 14 438 :=
  floor4_step 1 1 3 14 438 0 317 365 317 354 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_3_14) (fun _ => v1_1_2_14) (fun _ => v1_1_3_13) (fun _ => v0_2_3_14) (by decide)
theorem v1_1_4_13 : Floor4 α 1 1 4 13 400 :=
  floor4_step 1 1 4 13 400 0 291 317 291 326 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_4_13) (fun _ => v1_1_3_13) (fun _ => v1_1_4_12) (fun _ => v0_2_4_13) (by decide)
theorem v1_1_5_12 : Floor4 α 1 1 5 12 377 :=
  floor4_step 1 1 5 12 377 0 275 291 275 310 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_5_12) (fun _ => v1_1_4_12) (fun _ => v1_1_5_11) (fun _ => v0_2_5_12) (by decide)
theorem v1_1_6_11 : Floor4 α 1 1 6 11 363 :=
  floor4_step 1 1 6 11 363 0 266 275 266 299 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_6_11) (fun _ => v1_1_5_11) (fun _ => v1_1_6_10) (fun _ => v0_2_6_11) (by decide)
theorem v1_1_7_10 : Floor4 α 1 1 7 10 355 :=
  floor4_step 1 1 7 10 355 0 261 266 261 294 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_7_10) (fun _ => v1_1_6_10) (fun _ => v1_1_7_9) (fun _ => v0_2_7_10) (by decide)
theorem v1_1_8_9 : Floor4 α 1 1 8 9 351 :=
  floor4_step 1 1 8 9 351 0 259 261 259 291 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_8_9) (fun _ => v1_1_7_9) (fun _ => v1_1_8_8) (fun _ => v0_2_8_9) (by decide)
theorem v1_1_9_8 : Floor4 α 1 1 9 8 351 :=
  floor4_step 1 1 9 8 351 0 259 259 261 291 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_9_8) (fun _ => v1_1_8_8) (fun _ => v1_1_9_7) (fun _ => v0_2_9_8) (by decide)
theorem v1_1_10_7 : Floor4 α 1 1 10 7 355 :=
  floor4_step 1 1 10 7 355 0 261 261 266 294 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_10_7) (fun _ => v1_1_9_7) (fun _ => v1_1_10_6) (fun _ => v0_2_10_7) (by decide)
theorem v1_1_11_6 : Floor4 α 1 1 11 6 363 :=
  floor4_step 1 1 11 6 363 0 266 266 275 299 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_11_6) (fun _ => v1_1_10_6) (fun _ => v1_1_11_5) (fun _ => v0_2_11_6) (by decide)
theorem v1_1_12_5 : Floor4 α 1 1 12 5 377 :=
  floor4_step 1 1 12 5 377 0 275 275 291 310 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_12_5) (fun _ => v1_1_11_5) (fun _ => v1_1_12_4) (fun _ => v0_2_12_5) (by decide)
theorem v1_1_13_4 : Floor4 α 1 1 13 4 400 :=
  floor4_step 1 1 13 4 400 0 291 291 317 326 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_13_4) (fun _ => v1_1_12_4) (fun _ => v1_1_13_3) (fun _ => v0_2_13_4) (by decide)
theorem v1_1_14_3 : Floor4 α 1 1 14 3 438 :=
  floor4_step 1 1 14 3 438 0 317 317 365 354 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_14_3) (fun _ => v1_1_13_3) (fun _ => v1_1_14_2) (fun _ => v0_2_14_3) (by decide)
theorem v1_1_15_2 : Floor4 α 1 1 15 2 504 :=
  floor4_step 1 1 15 2 504 0 365 365 453 405 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_15_2) (fun _ => v1_1_14_2) (fun _ => v1_1_15_1) (fun _ => v0_2_15_2) (by decide)
theorem v1_1_16_1 : Floor4 α 1 1 16 1 622 :=
  floor4_step 1 1 16 1 622 0 453 453 622 499 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_16_1) (fun _ => v1_1_15_1) (fun _ => v1_1_16_0) (fun _ => v0_2_16_1) (by decide)
theorem v1_1_17_0 : Floor4 α 1 1 17 0 837 :=
  floor4_step 1 1 17 0 837 0 622 622 0 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_0_17_0) (fun _ => v1_1_16_0) (fun _ => floor_zero _) (fun _ => v0_2_17_0) (by decide)
theorem v1_2_0_16 : Floor4 α 1 2 0 16 837 :=
  floor4_step 1 2 0 16 837 0 622 0 622 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_0_16) (fun _ => floor_zero _) (fun _ => v1_2_0_15) (fun _ => v0_3_0_16) (by decide)
theorem v1_2_1_15 : Floor4 α 1 2 1 15 622 :=
  floor4_step 1 2 1 15 622 0 453 622 453 499 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_1_15) (fun _ => v1_2_0_15) (fun _ => v1_2_1_14) (fun _ => v0_3_1_15) (by decide)
theorem v1_2_2_14 : Floor4 α 1 2 2 14 505 :=
  floor4_step 1 2 2 14 505 0 365 453 366 405 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_2_14) (fun _ => v1_2_1_14) (fun _ => v1_2_2_13) (fun _ => v0_3_2_14) (by decide)
theorem v1_2_3_13 : Floor4 α 1 2 3 13 439 :=
  floor4_step 1 2 3 13 439 0 317 366 318 354 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_3_13) (fun _ => v1_2_2_13) (fun _ => v1_2_3_12) (fun _ => v0_3_3_13) (by decide)
theorem v1_2_4_12 : Floor4 α 1 2 4 12 401 :=
  floor4_step 1 2 4 12 401 0 291 318 292 326 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_4_12) (fun _ => v1_2_3_12) (fun _ => v1_2_4_11) (fun _ => v0_3_4_12) (by decide)
theorem v1_2_5_11 : Floor4 α 1 2 5 11 378 :=
  floor4_step 1 2 5 11 378 0 275 292 276 310 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_5_11) (fun _ => v1_2_4_11) (fun _ => v1_2_5_10) (fun _ => v0_3_5_11) (by decide)
theorem v1_2_6_10 : Floor4 α 1 2 6 10 365 :=
  floor4_step 1 2 6 10 365 0 266 276 268 299 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_6_10) (fun _ => v1_2_5_10) (fun _ => v1_2_6_9) (fun _ => v0_3_6_10) (by decide)
theorem v1_2_7_9 : Floor4 α 1 2 7 9 359 :=
  floor4_step 1 2 7 9 359 0 261 268 265 294 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_7_9) (fun _ => v1_2_6_9) (fun _ => v1_2_7_8) (fun _ => v0_3_7_9) (by decide)
theorem v1_2_8_8 : Floor4 α 1 2 8 8 357 :=
  floor4_step 1 2 8 8 357 0 259 265 265 292 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_8_8) (fun _ => v1_2_7_8) (fun _ => v1_2_8_7) (fun _ => v0_3_8_8) (by decide)
theorem v1_2_9_7 : Floor4 α 1 2 9 7 359 :=
  floor4_step 1 2 9 7 359 0 261 265 268 294 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_9_7) (fun _ => v1_2_8_7) (fun _ => v1_2_9_6) (fun _ => v0_3_9_7) (by decide)
theorem v1_2_10_6 : Floor4 α 1 2 10 6 365 :=
  floor4_step 1 2 10 6 365 0 266 268 276 299 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_10_6) (fun _ => v1_2_9_6) (fun _ => v1_2_10_5) (fun _ => v0_3_10_6) (by decide)
theorem v1_2_11_5 : Floor4 α 1 2 11 5 378 :=
  floor4_step 1 2 11 5 378 0 275 276 292 310 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_11_5) (fun _ => v1_2_10_5) (fun _ => v1_2_11_4) (fun _ => v0_3_11_5) (by decide)
theorem v1_2_12_4 : Floor4 α 1 2 12 4 401 :=
  floor4_step 1 2 12 4 401 0 291 292 318 326 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_12_4) (fun _ => v1_2_11_4) (fun _ => v1_2_12_3) (fun _ => v0_3_12_4) (by decide)
theorem v1_2_13_3 : Floor4 α 1 2 13 3 439 :=
  floor4_step 1 2 13 3 439 0 317 318 366 354 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_13_3) (fun _ => v1_2_12_3) (fun _ => v1_2_13_2) (fun _ => v0_3_13_3) (by decide)
theorem v1_2_14_2 : Floor4 α 1 2 14 2 505 :=
  floor4_step 1 2 14 2 505 0 365 366 453 405 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_14_2) (fun _ => v1_2_13_2) (fun _ => v1_2_14_1) (fun _ => v0_3_14_2) (by decide)
theorem v1_2_15_1 : Floor4 α 1 2 15 1 622 :=
  floor4_step 1 2 15 1 622 0 453 453 622 499 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_15_1) (fun _ => v1_2_14_1) (fun _ => v1_2_15_0) (fun _ => v0_3_15_1) (by decide)
theorem v1_2_16_0 : Floor4 α 1 2 16 0 837 :=
  floor4_step 1 2 16 0 837 0 622 622 0 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_1_16_0) (fun _ => v1_2_15_0) (fun _ => floor_zero _) (fun _ => v0_3_16_0) (by decide)
theorem v1_3_0_15 : Floor4 α 1 3 0 15 837 :=
  floor4_step 1 3 0 15 837 0 622 0 622 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_0_15) (fun _ => floor_zero _) (fun _ => v1_3_0_14) (fun _ => v0_4_0_15) (by decide)
theorem v1_3_1_14 : Floor4 α 1 3 1 14 624 :=
  floor4_step 1 3 1 14 624 0 453 622 455 500 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_1_14) (fun _ => v1_3_0_14) (fun _ => v1_3_1_13) (fun _ => v0_4_1_14) (by decide)
theorem v1_3_2_13 : Floor4 α 1 3 2 13 509 :=
  floor4_step 1 3 2 13 509 0 366 455 370 407 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_2_13) (fun _ => v1_3_1_13) (fun _ => v1_3_2_12) (fun _ => v0_4_2_13) (by decide)
theorem v1_3_3_12 : Floor4 α 1 3 3 12 445 :=
  floor4_step 1 3 3 12 445 0 318 370 324 357 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_3_12) (fun _ => v1_3_2_12) (fun _ => v1_3_3_11) (fun _ => v0_4_3_12) (by decide)
theorem v1_3_4_11 : Floor4 α 1 3 4 11 409 :=
  floor4_step 1 3 4 11 409 0 292 324 300 330 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_4_11) (fun _ => v1_3_3_11) (fun _ => v1_3_4_10) (fun _ => v0_4_4_11) (by decide)
theorem v1_3_5_10 : Floor4 α 1 3 5 10 389 :=
  floor4_step 1 3 5 10 389 0 276 300 287 315 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_5_10) (fun _ => v1_3_4_10) (fun _ => v1_3_5_9) (fun _ => v0_4_5_10) (by decide)
theorem v1_3_6_9 : Floor4 α 1 3 6 9 378 :=
  floor4_step 1 3 6 9 378 0 268 287 280 305 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_6_9) (fun _ => v1_3_5_9) (fun _ => v1_3_6_8) (fun _ => v0_4_6_9) (by decide)
theorem v1_3_7_8 : Floor4 α 1 3 7 8 372 :=
  floor4_step 1 3 7 8 372 0 265 280 277 301 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_7_8) (fun _ => v1_3_6_8) (fun _ => v1_3_7_7) (fun _ => v0_4_7_8) (by decide)
theorem v1_3_8_7 : Floor4 α 1 3 8 7 372 :=
  floor4_step 1 3 8 7 372 0 265 277 280 301 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_8_7) (fun _ => v1_3_7_7) (fun _ => v1_3_8_6) (fun _ => v0_4_8_7) (by decide)
theorem v1_3_9_6 : Floor4 α 1 3 9 6 378 :=
  floor4_step 1 3 9 6 378 0 268 280 287 305 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_9_6) (fun _ => v1_3_8_6) (fun _ => v1_3_9_5) (fun _ => v0_4_9_6) (by decide)
theorem v1_3_10_5 : Floor4 α 1 3 10 5 389 :=
  floor4_step 1 3 10 5 389 0 276 287 300 315 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_10_5) (fun _ => v1_3_9_5) (fun _ => v1_3_10_4) (fun _ => v0_4_10_5) (by decide)
theorem v1_3_11_4 : Floor4 α 1 3 11 4 409 :=
  floor4_step 1 3 11 4 409 0 292 300 324 330 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_11_4) (fun _ => v1_3_10_4) (fun _ => v1_3_11_3) (fun _ => v0_4_11_4) (by decide)
theorem v1_3_12_3 : Floor4 α 1 3 12 3 445 :=
  floor4_step 1 3 12 3 445 0 318 324 370 357 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_12_3) (fun _ => v1_3_11_3) (fun _ => v1_3_12_2) (fun _ => v0_4_12_3) (by decide)
theorem v1_3_13_2 : Floor4 α 1 3 13 2 509 :=
  floor4_step 1 3 13 2 509 0 366 370 455 407 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_13_2) (fun _ => v1_3_12_2) (fun _ => v1_3_13_1) (fun _ => v0_4_13_2) (by decide)
theorem v1_3_14_1 : Floor4 α 1 3 14 1 624 :=
  floor4_step 1 3 14 1 624 0 453 455 622 500 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_14_1) (fun _ => v1_3_13_1) (fun _ => v1_3_14_0) (fun _ => v0_4_14_1) (by decide)
theorem v1_3_15_0 : Floor4 α 1 3 15 0 837 :=
  floor4_step 1 3 15 0 837 0 622 622 0 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_2_15_0) (fun _ => v1_3_14_0) (fun _ => floor_zero _) (fun _ => v0_4_15_0) (by decide)
theorem v1_4_0_14 : Floor4 α 1 4 0 14 837 :=
  floor4_step 1 4 0 14 837 0 622 0 622 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_0_14) (fun _ => floor_zero _) (fun _ => v1_4_0_13) (fun _ => v0_5_0_14) (by decide)
theorem v1_4_1_13 : Floor4 α 1 4 1 13 631 :=
  floor4_step 1 4 1 13 631 0 455 622 462 504 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_1_13) (fun _ => v1_4_0_13) (fun _ => v1_4_1_12) (fun _ => v0_5_1_13) (by decide)
theorem v1_4_2_12 : Floor4 α 1 4 2 12 522 :=
  floor4_step 1 4 2 12 522 0 370 462 382 415 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_2_12) (fun _ => v1_4_1_12) (fun _ => v1_4_2_11) (fun _ => v0_5_2_12) (by decide)
theorem v1_4_3_11 : Floor4 α 1 4 3 11 462 :=
  floor4_step 1 4 3 11 462 0 324 382 341 368 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_3_11) (fun _ => v1_4_2_11) (fun _ => v1_4_3_10) (fun _ => v0_5_3_11) (by decide)
theorem v1_4_4_10 : Floor4 α 1 4 4 10 430 :=
  floor4_step 1 4 4 10 430 0 300 341 320 343 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_4_10) (fun _ => v1_4_3_10) (fun _ => v1_4_4_9) (fun _ => v0_5_4_10) (by decide)
theorem v1_4_5_9 : Floor4 α 1 4 5 9 414 :=
  floor4_step 1 4 5 9 414 0 287 320 310 329 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_5_9) (fun _ => v1_4_4_9) (fun _ => v1_4_5_8) (fun _ => v0_5_5_9) (by decide)
theorem v1_4_6_8 : Floor4 α 1 4 6 8 405 :=
  floor4_step 1 4 6 8 405 0 280 310 306 323 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_6_8) (fun _ => v1_4_5_8) (fun _ => v1_4_6_7) (fun _ => v0_5_6_8) (by decide)
theorem v1_4_7_7 : Floor4 α 1 4 7 7 403 :=
  floor4_step 1 4 7 7 403 0 277 306 306 321 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_7_7) (fun _ => v1_4_6_7) (fun _ => v1_4_7_6) (fun _ => v0_5_7_7) (by decide)
theorem v1_4_8_6 : Floor4 α 1 4 8 6 405 :=
  floor4_step 1 4 8 6 405 0 280 306 310 323 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_8_6) (fun _ => v1_4_7_6) (fun _ => v1_4_8_5) (fun _ => v0_5_8_6) (by decide)
theorem v1_4_9_5 : Floor4 α 1 4 9 5 414 :=
  floor4_step 1 4 9 5 414 0 287 310 320 329 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_9_5) (fun _ => v1_4_8_5) (fun _ => v1_4_9_4) (fun _ => v0_5_9_5) (by decide)
theorem v1_4_10_4 : Floor4 α 1 4 10 4 430 :=
  floor4_step 1 4 10 4 430 0 300 320 341 343 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_10_4) (fun _ => v1_4_9_4) (fun _ => v1_4_10_3) (fun _ => v0_5_10_4) (by decide)
theorem v1_4_11_3 : Floor4 α 1 4 11 3 462 :=
  floor4_step 1 4 11 3 462 0 324 341 382 368 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_11_3) (fun _ => v1_4_10_3) (fun _ => v1_4_11_2) (fun _ => v0_5_11_3) (by decide)
theorem v1_4_12_2 : Floor4 α 1 4 12 2 522 :=
  floor4_step 1 4 12 2 522 0 370 382 462 415 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_12_2) (fun _ => v1_4_11_2) (fun _ => v1_4_12_1) (fun _ => v0_5_12_2) (by decide)
theorem v1_4_13_1 : Floor4 α 1 4 13 1 631 :=
  floor4_step 1 4 13 1 631 0 455 462 622 504 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_13_1) (fun _ => v1_4_12_1) (fun _ => v1_4_13_0) (fun _ => v0_5_13_1) (by decide)
theorem v1_4_14_0 : Floor4 α 1 4 14 0 837 :=
  floor4_step 1 4 14 0 837 0 622 622 0 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_3_14_0) (fun _ => v1_4_13_0) (fun _ => floor_zero _) (fun _ => v0_5_14_0) (by decide)
theorem v1_5_0_13 : Floor4 α 1 5 0 13 837 :=
  floor4_step 1 5 0 13 837 0 622 0 622 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_0_13) (fun _ => floor_zero _) (fun _ => v1_5_0_12) (fun _ => v0_6_0_13) (by decide)
theorem v1_5_1_12 : Floor4 α 1 5 1 12 644 :=
  floor4_step 1 5 1 12 644 0 462 622 474 513 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_1_12) (fun _ => v1_5_0_12) (fun _ => v1_5_1_11) (fun _ => v0_6_1_12) (by decide)
theorem v1_5_2_11 : Floor4 α 1 5 2 11 544 :=
  floor4_step 1 5 2 11 544 0 382 474 403 431 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_2_11) (fun _ => v1_5_1_11) (fun _ => v1_5_2_10) (fun _ => v0_6_2_11) (by decide)
theorem v1_5_3_10 : Floor4 α 1 5 3 10 493 :=
  floor4_step 1 5 3 10 493 0 341 403 369 390 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_3_10) (fun _ => v1_5_2_10) (fun _ => v1_5_3_9) (fun _ => v0_6_3_10) (by decide)
theorem v1_5_4_9 : Floor4 α 1 5 4 9 468 :=
  floor4_step 1 5 4 9 468 0 320 369 355 369 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_4_9) (fun _ => v1_5_3_9) (fun _ => v1_5_4_8) (fun _ => v0_6_4_9) (by decide)
theorem v1_5_5_8 : Floor4 α 1 5 5 8 457 :=
  floor4_step 1 5 5 8 457 0 310 355 350 359 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_5_8) (fun _ => v1_5_4_8) (fun _ => v1_5_5_7) (fun _ => v0_6_5_8) (by decide)
theorem v1_5_6_7 : Floor4 α 1 5 6 7 453 :=
  floor4_step 1 5 6 7 453 0 306 350 349 355 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_6_7) (fun _ => v1_5_5_7) (fun _ => v1_5_6_6) (fun _ => v0_6_6_7) (by decide)
theorem v1_5_7_6 : Floor4 α 1 5 7 6 453 :=
  floor4_step 1 5 7 6 453 0 306 349 350 355 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_7_6) (fun _ => v1_5_6_6) (fun _ => v1_5_7_5) (fun _ => v0_6_7_6) (by decide)
theorem v1_5_8_5 : Floor4 α 1 5 8 5 457 :=
  floor4_step 1 5 8 5 457 0 310 350 355 359 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_8_5) (fun _ => v1_5_7_5) (fun _ => v1_5_8_4) (fun _ => v0_6_8_5) (by decide)
theorem v1_5_9_4 : Floor4 α 1 5 9 4 468 :=
  floor4_step 1 5 9 4 468 0 320 355 369 369 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_9_4) (fun _ => v1_5_8_4) (fun _ => v1_5_9_3) (fun _ => v0_6_9_4) (by decide)
theorem v1_5_10_3 : Floor4 α 1 5 10 3 493 :=
  floor4_step 1 5 10 3 493 0 341 369 403 390 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_10_3) (fun _ => v1_5_9_3) (fun _ => v1_5_10_2) (fun _ => v0_6_10_3) (by decide)
theorem v1_5_11_2 : Floor4 α 1 5 11 2 544 :=
  floor4_step 1 5 11 2 544 0 382 403 474 431 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_11_2) (fun _ => v1_5_10_2) (fun _ => v1_5_11_1) (fun _ => v0_6_11_2) (by decide)
theorem v1_5_12_1 : Floor4 α 1 5 12 1 644 :=
  floor4_step 1 5 12 1 644 0 462 474 622 513 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_12_1) (fun _ => v1_5_11_1) (fun _ => v1_5_12_0) (fun _ => v0_6_12_1) (by decide)
theorem v1_5_13_0 : Floor4 α 1 5 13 0 837 :=
  floor4_step 1 5 13 0 837 0 622 622 0 678 (by decide)
    (fun _ => floor_zero _) (fun _ => v1_4_13_0) (fun _ => v1_5_12_0) (fun _ => floor_zero _) (fun _ => v0_6_13_0) (by decide)
theorem v2_0_0_16 : Floor4 α 2 0 0 16 774 :=
  floor4_step 2 0 0 16 774 0 0 0 570 622 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_15) (fun _ => v1_1_0_16) (by decide)
theorem v2_0_1_15 : Floor4 α 2 0 1 15 570 :=
  floor4_step 2 0 1 15 570 0 0 570 411 453 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_0_15) (fun _ => v2_0_1_14) (fun _ => v1_1_1_15) (by decide)
theorem v2_0_2_14 : Floor4 α 2 0 2 14 457 :=
  floor4_step 2 0 2 14 457 0 0 411 326 365 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_1_14) (fun _ => v2_0_2_13) (fun _ => v1_1_2_14) (by decide)
theorem v2_0_3_13 : Floor4 α 2 0 3 13 394 :=
  floor4_step 2 0 3 13 394 0 0 326 281 317 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_2_13) (fun _ => v2_0_3_12) (fun _ => v1_1_3_13) (by decide)
theorem v2_0_4_12 : Floor4 α 2 0 4 12 357 :=
  floor4_step 2 0 4 12 357 0 0 281 255 291 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_3_12) (fun _ => v2_0_4_11) (fun _ => v1_1_4_12) (by decide)
theorem v2_0_5_11 : Floor4 α 2 0 5 11 336 :=
  floor4_step 2 0 5 11 336 0 0 255 241 275 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_4_11) (fun _ => v2_0_5_10) (fun _ => v1_1_5_11) (by decide)
theorem v2_0_6_10 : Floor4 α 2 0 6 10 324 :=
  floor4_step 2 0 6 10 324 0 0 241 235 266 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_5_10) (fun _ => v2_0_6_9) (fun _ => v1_1_6_10) (by decide)
theorem v2_0_7_9 : Floor4 α 2 0 7 9 318 :=
  floor4_step 2 0 7 9 318 0 0 235 231 261 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_6_9) (fun _ => v2_0_7_8) (fun _ => v1_1_7_9) (by decide)
theorem v2_0_8_8 : Floor4 α 2 0 8 8 316 :=
  floor4_step 2 0 8 8 316 0 0 231 231 259 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_7_8) (fun _ => v2_0_8_7) (fun _ => v1_1_8_8) (by decide)
theorem v2_0_9_7 : Floor4 α 2 0 9 7 318 :=
  floor4_step 2 0 9 7 318 0 0 231 235 261 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_8_7) (fun _ => v2_0_9_6) (fun _ => v1_1_9_7) (by decide)
theorem v2_0_10_6 : Floor4 α 2 0 10 6 324 :=
  floor4_step 2 0 10 6 324 0 0 235 241 266 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_9_6) (fun _ => v2_0_10_5) (fun _ => v1_1_10_6) (by decide)
theorem v2_0_11_5 : Floor4 α 2 0 11 5 336 :=
  floor4_step 2 0 11 5 336 0 0 241 255 275 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_10_5) (fun _ => v2_0_11_4) (fun _ => v1_1_11_5) (by decide)
theorem v2_0_12_4 : Floor4 α 2 0 12 4 357 :=
  floor4_step 2 0 12 4 357 0 0 255 281 291 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_11_4) (fun _ => v2_0_12_3) (fun _ => v1_1_12_4) (by decide)
theorem v2_0_13_3 : Floor4 α 2 0 13 3 394 :=
  floor4_step 2 0 13 3 394 0 0 281 326 317 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_12_3) (fun _ => v2_0_13_2) (fun _ => v1_1_13_3) (by decide)
theorem v2_0_14_2 : Floor4 α 2 0 14 2 457 :=
  floor4_step 2 0 14 2 457 0 0 326 411 365 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_13_2) (fun _ => v2_0_14_1) (fun _ => v1_1_14_2) (by decide)
theorem v2_0_15_1 : Floor4 α 2 0 15 1 570 :=
  floor4_step 2 0 15 1 570 0 0 411 570 453 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_14_1) (fun _ => v2_0_15_0) (fun _ => v1_1_15_1) (by decide)
theorem v2_0_16_0 : Floor4 α 2 0 16 0 774 :=
  floor4_step 2 0 16 0 774 0 0 570 0 622 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v2_0_15_0) (fun _ => floor_zero _) (fun _ => v1_1_16_0) (by decide)
theorem v2_1_0_15 : Floor4 α 2 1 0 15 774 :=
  floor4_step 2 1 0 15 774 0 570 0 570 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_0_15) (fun _ => floor_zero _) (fun _ => v2_1_0_14) (fun _ => v1_2_0_15) (by decide)
theorem v2_1_1_14 : Floor4 α 2 1 1 14 570 :=
  floor4_step 2 1 1 14 570 0 411 570 411 453 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_1_14) (fun _ => v2_1_0_14) (fun _ => v2_1_1_13) (fun _ => v1_2_1_14) (by decide)
theorem v2_1_2_13 : Floor4 α 2 1 2 13 459 :=
  floor4_step 2 1 2 13 459 0 326 411 328 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_2_13) (fun _ => v2_1_1_13) (fun _ => v2_1_2_12) (fun _ => v1_2_2_13) (by decide)
theorem v2_1_3_12 : Floor4 α 2 1 3 12 397 :=
  floor4_step 2 1 3 12 397 0 281 328 284 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_3_12) (fun _ => v2_1_2_12) (fun _ => v2_1_3_11) (fun _ => v1_2_3_12) (by decide)
theorem v2_1_4_11 : Floor4 α 2 1 4 11 361 :=
  floor4_step 2 1 4 11 361 0 255 284 259 292 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_4_11) (fun _ => v2_1_3_11) (fun _ => v2_1_4_10) (fun _ => v1_2_4_11) (by decide)
theorem v2_1_5_10 : Floor4 α 2 1 5 10 341 :=
  floor4_step 2 1 5 10 341 0 241 259 247 276 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_5_10) (fun _ => v2_1_4_10) (fun _ => v2_1_5_9) (fun _ => v1_2_5_10) (by decide)
theorem v2_1_6_9 : Floor4 α 2 1 6 9 332 :=
  floor4_step 2 1 6 9 332 0 235 247 242 268 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_6_9) (fun _ => v2_1_5_9) (fun _ => v2_1_6_8) (fun _ => v1_2_6_9) (by decide)
theorem v2_1_7_8 : Floor4 α 2 1 7 8 327 :=
  floor4_step 2 1 7 8 327 0 231 242 240 265 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_7_8) (fun _ => v2_1_6_8) (fun _ => v2_1_7_7) (fun _ => v1_2_7_8) (by decide)
theorem v2_1_8_7 : Floor4 α 2 1 8 7 327 :=
  floor4_step 2 1 8 7 327 0 231 240 242 265 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_8_7) (fun _ => v2_1_7_7) (fun _ => v2_1_8_6) (fun _ => v1_2_8_7) (by decide)
theorem v2_1_9_6 : Floor4 α 2 1 9 6 332 :=
  floor4_step 2 1 9 6 332 0 235 242 247 268 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_9_6) (fun _ => v2_1_8_6) (fun _ => v2_1_9_5) (fun _ => v1_2_9_6) (by decide)
theorem v2_1_10_5 : Floor4 α 2 1 10 5 341 :=
  floor4_step 2 1 10 5 341 0 241 247 259 276 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_10_5) (fun _ => v2_1_9_5) (fun _ => v2_1_10_4) (fun _ => v1_2_10_5) (by decide)
theorem v2_1_11_4 : Floor4 α 2 1 11 4 361 :=
  floor4_step 2 1 11 4 361 0 255 259 284 292 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_11_4) (fun _ => v2_1_10_4) (fun _ => v2_1_11_3) (fun _ => v1_2_11_4) (by decide)
theorem v2_1_12_3 : Floor4 α 2 1 12 3 397 :=
  floor4_step 2 1 12 3 397 0 281 284 328 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_12_3) (fun _ => v2_1_11_3) (fun _ => v2_1_12_2) (fun _ => v1_2_12_3) (by decide)
theorem v2_1_13_2 : Floor4 α 2 1 13 2 459 :=
  floor4_step 2 1 13 2 459 0 326 328 411 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_13_2) (fun _ => v2_1_12_2) (fun _ => v2_1_13_1) (fun _ => v1_2_13_2) (by decide)
theorem v2_1_14_1 : Floor4 α 2 1 14 1 570 :=
  floor4_step 2 1 14 1 570 0 411 411 570 453 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_14_1) (fun _ => v2_1_13_1) (fun _ => v2_1_14_0) (fun _ => v1_2_14_1) (by decide)
theorem v2_1_15_0 : Floor4 α 2 1 15 0 774 :=
  floor4_step 2 1 15 0 774 0 570 570 0 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_0_15_0) (fun _ => v2_1_14_0) (fun _ => floor_zero _) (fun _ => v1_2_15_0) (by decide)
theorem v2_2_0_14 : Floor4 α 2 2 0 14 774 :=
  floor4_step 2 2 0 14 774 0 570 0 570 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_0_14) (fun _ => floor_zero _) (fun _ => v2_2_0_13) (fun _ => v1_3_0_14) (by decide)
theorem v2_2_1_13 : Floor4 α 2 2 1 13 573 :=
  floor4_step 2 2 1 13 573 0 411 570 414 455 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_1_13) (fun _ => v2_2_0_13) (fun _ => v2_2_1_12) (fun _ => v1_3_1_13) (by decide)
theorem v2_2_2_12 : Floor4 α 2 2 2 12 466 :=
  floor4_step 2 2 2 12 466 0 328 414 335 370 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_2_12) (fun _ => v2_2_1_12) (fun _ => v2_2_2_11) (fun _ => v1_3_2_12) (by decide)
theorem v2_2_3_11 : Floor4 α 2 2 3 11 408 :=
  floor4_step 2 2 3 11 408 0 284 335 295 324 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_3_11) (fun _ => v2_2_2_11) (fun _ => v2_2_3_10) (fun _ => v1_3_3_11) (by decide)
theorem v2_2_4_10 : Floor4 α 2 2 4 10 377 :=
  floor4_step 2 2 4 10 377 0 259 295 275 300 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_4_10) (fun _ => v2_2_3_10) (fun _ => v2_2_4_9) (fun _ => v1_3_4_10) (by decide)
theorem v2_2_5_9 : Floor4 α 2 2 5 9 361 :=
  floor4_step 2 2 5 9 361 0 247 275 266 287 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_5_9) (fun _ => v2_2_4_9) (fun _ => v2_2_5_8) (fun _ => v1_3_5_9) (by decide)
theorem v2_2_6_8 : Floor4 α 2 2 6 8 354 :=
  floor4_step 2 2 6 8 354 0 242 266 262 280 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_6_8) (fun _ => v2_2_5_8) (fun _ => v2_2_6_7) (fun _ => v1_3_6_8) (by decide)
theorem v2_2_7_7 : Floor4 α 2 2 7 7 351 :=
  floor4_step 2 2 7 7 351 0 240 262 262 277 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_7_7) (fun _ => v2_2_6_7) (fun _ => v2_2_7_6) (fun _ => v1_3_7_7) (by decide)
theorem v2_2_8_6 : Floor4 α 2 2 8 6 354 :=
  floor4_step 2 2 8 6 354 0 242 262 266 280 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_8_6) (fun _ => v2_2_7_6) (fun _ => v2_2_8_5) (fun _ => v1_3_8_6) (by decide)
theorem v2_2_9_5 : Floor4 α 2 2 9 5 361 :=
  floor4_step 2 2 9 5 361 0 247 266 275 287 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_9_5) (fun _ => v2_2_8_5) (fun _ => v2_2_9_4) (fun _ => v1_3_9_5) (by decide)
theorem v2_2_10_4 : Floor4 α 2 2 10 4 377 :=
  floor4_step 2 2 10 4 377 0 259 275 295 300 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_10_4) (fun _ => v2_2_9_4) (fun _ => v2_2_10_3) (fun _ => v1_3_10_4) (by decide)
theorem v2_2_11_3 : Floor4 α 2 2 11 3 408 :=
  floor4_step 2 2 11 3 408 0 284 295 335 324 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_11_3) (fun _ => v2_2_10_3) (fun _ => v2_2_11_2) (fun _ => v1_3_11_3) (by decide)
theorem v2_2_12_2 : Floor4 α 2 2 12 2 466 :=
  floor4_step 2 2 12 2 466 0 328 335 414 370 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_12_2) (fun _ => v2_2_11_2) (fun _ => v2_2_12_1) (fun _ => v1_3_12_2) (by decide)
theorem v2_2_13_1 : Floor4 α 2 2 13 1 573 :=
  floor4_step 2 2 13 1 573 0 411 414 570 455 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_13_1) (fun _ => v2_2_12_1) (fun _ => v2_2_13_0) (fun _ => v1_3_13_1) (by decide)
theorem v2_2_14_0 : Floor4 α 2 2 14 0 774 :=
  floor4_step 2 2 14 0 774 0 570 570 0 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_1_14_0) (fun _ => v2_2_13_0) (fun _ => floor_zero _) (fun _ => v1_3_14_0) (by decide)
theorem v2_3_0_13 : Floor4 α 2 3 0 13 774 :=
  floor4_step 2 3 0 13 774 0 570 0 570 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_0_13) (fun _ => floor_zero _) (fun _ => v2_3_0_12) (fun _ => v1_4_0_13) (by decide)
theorem v2_3_1_12 : Floor4 α 2 3 1 12 583 :=
  floor4_step 2 3 1 12 583 0 414 570 423 462 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_1_12) (fun _ => v2_3_0_12) (fun _ => v2_3_1_11) (fun _ => v1_4_1_12) (by decide)
theorem v2_3_2_11 : Floor4 α 2 3 2 11 484 :=
  floor4_step 2 3 2 11 484 0 335 423 352 382 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_2_11) (fun _ => v2_3_1_11) (fun _ => v2_3_2_10) (fun _ => v1_4_2_11) (by decide)
theorem v2_3_3_10 : Floor4 α 2 3 3 10 433 :=
  floor4_step 2 3 3 10 433 0 295 352 318 341 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_3_10) (fun _ => v2_3_2_10) (fun _ => v2_3_3_9) (fun _ => v1_4_3_10) (by decide)
theorem v2_3_4_9 : Floor4 α 2 3 4 9 408 :=
  floor4_step 2 3 4 9 408 0 275 318 304 320 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_4_9) (fun _ => v2_3_3_9) (fun _ => v2_3_4_8) (fun _ => v1_4_4_9) (by decide)
theorem v2_3_5_8 : Floor4 α 2 3 5 8 397 :=
  floor4_step 2 3 5 8 397 0 266 304 299 310 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_5_8) (fun _ => v2_3_4_8) (fun _ => v2_3_5_7) (fun _ => v1_4_5_8) (by decide)
theorem v2_3_6_7 : Floor4 α 2 3 6 7 393 :=
  floor4_step 2 3 6 7 393 0 262 299 298 306 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_6_7) (fun _ => v2_3_5_7) (fun _ => v2_3_6_6) (fun _ => v1_4_6_7) (by decide)
theorem v2_3_7_6 : Floor4 α 2 3 7 6 393 :=
  floor4_step 2 3 7 6 393 0 262 298 299 306 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_7_6) (fun _ => v2_3_6_6) (fun _ => v2_3_7_5) (fun _ => v1_4_7_6) (by decide)
theorem v2_3_8_5 : Floor4 α 2 3 8 5 397 :=
  floor4_step 2 3 8 5 397 0 266 299 304 310 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_8_5) (fun _ => v2_3_7_5) (fun _ => v2_3_8_4) (fun _ => v1_4_8_5) (by decide)
theorem v2_3_9_4 : Floor4 α 2 3 9 4 408 :=
  floor4_step 2 3 9 4 408 0 275 304 318 320 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_9_4) (fun _ => v2_3_8_4) (fun _ => v2_3_9_3) (fun _ => v1_4_9_4) (by decide)
theorem v2_3_10_3 : Floor4 α 2 3 10 3 433 :=
  floor4_step 2 3 10 3 433 0 295 318 352 341 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_10_3) (fun _ => v2_3_9_3) (fun _ => v2_3_10_2) (fun _ => v1_4_10_3) (by decide)
theorem v2_3_11_2 : Floor4 α 2 3 11 2 484 :=
  floor4_step 2 3 11 2 484 0 335 352 423 382 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_11_2) (fun _ => v2_3_10_2) (fun _ => v2_3_11_1) (fun _ => v1_4_11_2) (by decide)
theorem v2_3_12_1 : Floor4 α 2 3 12 1 583 :=
  floor4_step 2 3 12 1 583 0 414 423 570 462 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_12_1) (fun _ => v2_3_11_1) (fun _ => v2_3_12_0) (fun _ => v1_4_12_1) (by decide)
theorem v2_3_13_0 : Floor4 α 2 3 13 0 774 :=
  floor4_step 2 3 13 0 774 0 570 570 0 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_2_13_0) (fun _ => v2_3_12_0) (fun _ => floor_zero _) (fun _ => v1_4_13_0) (by decide)
theorem v2_4_0_12 : Floor4 α 2 4 0 12 774 :=
  floor4_step 2 4 0 12 774 0 570 0 570 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_0_12) (fun _ => floor_zero _) (fun _ => v2_4_0_11) (fun _ => v1_5_0_12) (by decide)
theorem v2_4_1_11 : Floor4 α 2 4 1 11 599 :=
  floor4_step 2 4 1 11 599 0 423 570 438 474 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_1_11) (fun _ => v2_4_0_11) (fun _ => v2_4_1_10) (fun _ => v1_5_1_11) (by decide)
theorem v2_4_2_10 : Floor4 α 2 4 2 10 512 :=
  floor4_step 2 4 2 10 512 0 352 438 378 403 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_2_10) (fun _ => v2_4_1_10) (fun _ => v2_4_2_9) (fun _ => v1_5_2_10) (by decide)
theorem v2_4_3_9 : Floor4 α 2 4 3 9 472 :=
  floor4_step 2 4 3 9 472 0 318 378 355 369 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_3_9) (fun _ => v2_4_2_9) (fun _ => v2_4_3_8) (fun _ => v1_5_3_9) (by decide)
theorem v2_4_4_8 : Floor4 α 2 4 4 8 456 :=
  floor4_step 2 4 4 8 456 0 304 355 348 355 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_4_8) (fun _ => v2_4_3_8) (fun _ => v2_4_4_7) (fun _ => v1_5_4_8) (by decide)
theorem v2_4_5_7 : Floor4 α 2 4 5 7 451 :=
  floor4_step 2 4 5 7 451 0 299 348 347 350 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_5_7) (fun _ => v2_4_4_7) (fun _ => v2_4_5_6) (fun _ => v1_5_5_7) (by decide)
theorem v2_4_6_6 : Floor4 α 2 4 6 6 451 :=
  floor4_step 2 4 6 6 451 0 298 347 347 349 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_6_6) (fun _ => v2_4_5_6) (fun _ => v2_4_6_5) (fun _ => v1_5_6_6) (by decide)
theorem v2_4_7_5 : Floor4 α 2 4 7 5 451 :=
  floor4_step 2 4 7 5 451 0 299 347 348 350 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_7_5) (fun _ => v2_4_6_5) (fun _ => v2_4_7_4) (fun _ => v1_5_7_5) (by decide)
theorem v2_4_8_4 : Floor4 α 2 4 8 4 456 :=
  floor4_step 2 4 8 4 456 0 304 348 355 355 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_8_4) (fun _ => v2_4_7_4) (fun _ => v2_4_8_3) (fun _ => v1_5_8_4) (by decide)
theorem v2_4_9_3 : Floor4 α 2 4 9 3 472 :=
  floor4_step 2 4 9 3 472 0 318 355 378 369 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_9_3) (fun _ => v2_4_8_3) (fun _ => v2_4_9_2) (fun _ => v1_5_9_3) (by decide)
theorem v2_4_10_2 : Floor4 α 2 4 10 2 512 :=
  floor4_step 2 4 10 2 512 0 352 378 438 403 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_10_2) (fun _ => v2_4_9_2) (fun _ => v2_4_10_1) (fun _ => v1_5_10_2) (by decide)
theorem v2_4_11_1 : Floor4 α 2 4 11 1 599 :=
  floor4_step 2 4 11 1 599 0 423 438 570 474 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_11_1) (fun _ => v2_4_10_1) (fun _ => v2_4_11_0) (fun _ => v1_5_11_1) (by decide)
theorem v2_4_12_0 : Floor4 α 2 4 12 0 774 :=
  floor4_step 2 4 12 0 774 0 570 570 0 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_3_12_0) (fun _ => v2_4_11_0) (fun _ => floor_zero _) (fun _ => v1_5_12_0) (by decide)
theorem v2_5_0_11 : Floor4 α 2 5 0 11 774 :=
  floor4_step 2 5 0 11 774 0 570 0 570 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_0_11) (fun _ => floor_zero _) (fun _ => v2_5_0_10) (fun _ => v1_6_0_11) (by decide)
theorem v2_5_1_10 : Floor4 α 2 5 1 10 619 :=
  floor4_step 2 5 1 10 619 0 438 570 456 491 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_1_10) (fun _ => v2_5_0_10) (fun _ => v2_5_1_9) (fun _ => v1_6_1_10) (by decide)
theorem v2_5_2_9 : Floor4 α 2 5 2 9 550 :=
  floor4_step 2 5 2 9 550 0 378 456 413 432 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_2_9) (fun _ => v2_5_1_9) (fun _ => v2_5_2_8) (fun _ => v1_6_2_9) (by decide)
theorem v2_5_3_8 : Floor4 α 2 5 3 8 524 :=
  floor4_step 2 5 3 8 524 0 355 413 400 409 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_3_8) (fun _ => v2_5_2_8) (fun _ => v2_5_3_7) (fun _ => v1_6_3_8) (by decide)
theorem v2_5_4_7 : Floor4 α 2 5 4 7 517 :=
  floor4_step 2 5 4 7 517 0 348 400 400 403 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_4_7) (fun _ => v2_5_3_7) (fun _ => v2_5_4_6) (fun _ => v1_6_4_7) (by decide)
theorem v2_5_5_6 : Floor4 α 2 5 5 6 517 :=
  floor4_step 2 5 5 6 517 0 347 400 401 402 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_5_6) (fun _ => v2_5_4_6) (fun _ => v2_5_5_5) (fun _ => v1_6_5_6) (by decide)
theorem v2_5_6_5 : Floor4 α 2 5 6 5 517 :=
  floor4_step 2 5 6 5 517 0 347 401 400 402 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_6_5) (fun _ => v2_5_5_5) (fun _ => v2_5_6_4) (fun _ => v1_6_6_5) (by decide)
theorem v2_5_7_4 : Floor4 α 2 5 7 4 517 :=
  floor4_step 2 5 7 4 517 0 348 400 400 403 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_7_4) (fun _ => v2_5_6_4) (fun _ => v2_5_7_3) (fun _ => v1_6_7_4) (by decide)
theorem v2_5_8_3 : Floor4 α 2 5 8 3 524 :=
  floor4_step 2 5 8 3 524 0 355 400 413 409 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_8_3) (fun _ => v2_5_7_3) (fun _ => v2_5_8_2) (fun _ => v1_6_8_3) (by decide)
theorem v2_5_9_2 : Floor4 α 2 5 9 2 550 :=
  floor4_step 2 5 9 2 550 0 378 413 456 432 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_9_2) (fun _ => v2_5_8_2) (fun _ => v2_5_9_1) (fun _ => v1_6_9_2) (by decide)
theorem v2_5_10_1 : Floor4 α 2 5 10 1 619 :=
  floor4_step 2 5 10 1 619 0 438 456 570 491 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_10_1) (fun _ => v2_5_9_1) (fun _ => v2_5_10_0) (fun _ => v1_6_10_1) (by decide)
theorem v2_5_11_0 : Floor4 α 2 5 11 0 774 :=
  floor4_step 2 5 11 0 774 0 570 570 0 622 (by decide)
    (fun _ => floor_zero _) (fun _ => v2_4_11_0) (fun _ => v2_5_10_0) (fun _ => floor_zero _) (fun _ => v1_6_11_0) (by decide)
theorem v3_0_0_14 : Floor4 α 3 0 0 14 713 :=
  floor4_step 3 0 0 14 713 0 0 0 519 570 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_13) (fun _ => v2_1_0_14) (by decide)
theorem v3_0_1_13 : Floor4 α 3 0 1 13 519 :=
  floor4_step 3 0 1 13 519 0 0 519 369 411 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_0_13) (fun _ => v3_0_1_12) (fun _ => v2_1_1_13) (by decide)
theorem v3_0_2_12 : Floor4 α 3 0 2 12 414 :=
  floor4_step 3 0 2 12 414 0 0 369 292 328 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_1_12) (fun _ => v3_0_2_11) (fun _ => v2_1_2_12) (by decide)
theorem v3_0_3_11 : Floor4 α 3 0 3 11 358 :=
  floor4_step 3 0 3 11 358 0 0 292 253 284 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_2_11) (fun _ => v3_0_3_10) (fun _ => v2_1_3_11) (by decide)
theorem v3_0_4_10 : Floor4 α 3 0 4 10 327 :=
  floor4_step 3 0 4 10 327 0 0 253 233 259 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_3_10) (fun _ => v3_0_4_9) (fun _ => v2_1_4_10) (by decide)
theorem v3_0_5_9 : Floor4 α 3 0 5 9 312 :=
  floor4_step 3 0 5 9 312 0 0 233 225 247 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_4_9) (fun _ => v3_0_5_8) (fun _ => v2_1_5_9) (by decide)
theorem v3_0_6_8 : Floor4 α 3 0 6 8 306 :=
  floor4_step 3 0 6 8 306 0 0 225 223 242 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_5_8) (fun _ => v3_0_6_7) (fun _ => v2_1_6_8) (by decide)
theorem v3_0_7_7 : Floor4 α 3 0 7 7 305 :=
  floor4_step 3 0 7 7 305 0 0 223 223 240 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_6_7) (fun _ => v3_0_7_6) (fun _ => v2_1_7_7) (by decide)
theorem v3_0_8_6 : Floor4 α 3 0 8 6 306 :=
  floor4_step 3 0 8 6 306 0 0 223 225 242 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_7_6) (fun _ => v3_0_8_5) (fun _ => v2_1_8_6) (by decide)
theorem v3_0_9_5 : Floor4 α 3 0 9 5 312 :=
  floor4_step 3 0 9 5 312 0 0 225 233 247 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_8_5) (fun _ => v3_0_9_4) (fun _ => v2_1_9_5) (by decide)
theorem v3_0_10_4 : Floor4 α 3 0 10 4 327 :=
  floor4_step 3 0 10 4 327 0 0 233 253 259 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_9_4) (fun _ => v3_0_10_3) (fun _ => v2_1_10_4) (by decide)
theorem v3_0_11_3 : Floor4 α 3 0 11 3 358 :=
  floor4_step 3 0 11 3 358 0 0 253 292 284 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_10_3) (fun _ => v3_0_11_2) (fun _ => v2_1_11_3) (by decide)
theorem v3_0_12_2 : Floor4 α 3 0 12 2 414 :=
  floor4_step 3 0 12 2 414 0 0 292 369 328 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_11_2) (fun _ => v3_0_12_1) (fun _ => v2_1_12_2) (by decide)
theorem v3_0_13_1 : Floor4 α 3 0 13 1 519 :=
  floor4_step 3 0 13 1 519 0 0 369 519 411 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_12_1) (fun _ => v3_0_13_0) (fun _ => v2_1_13_1) (by decide)
theorem v3_0_14_0 : Floor4 α 3 0 14 0 713 :=
  floor4_step 3 0 14 0 713 0 0 519 0 570 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v3_0_13_0) (fun _ => floor_zero _) (fun _ => v2_1_14_0) (by decide)
theorem v3_1_0_13 : Floor4 α 3 1 0 13 713 :=
  floor4_step 3 1 0 13 713 0 519 0 519 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_0_13) (fun _ => floor_zero _) (fun _ => v3_1_0_12) (fun _ => v2_2_0_13) (by decide)
theorem v3_1_1_12 : Floor4 α 3 1 1 12 524 :=
  floor4_step 3 1 1 12 524 0 369 519 374 414 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_1_12) (fun _ => v3_1_0_12) (fun _ => v3_1_1_11) (fun _ => v2_2_1_12) (by decide)
theorem v3_1_2_11 : Floor4 α 3 1 2 11 425 :=
  floor4_step 3 1 2 11 425 0 292 374 302 335 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_2_11) (fun _ => v3_1_1_11) (fun _ => v3_1_2_10) (fun _ => v2_2_2_11) (by decide)
theorem v3_1_3_10 : Floor4 α 3 1 3 10 376 :=
  floor4_step 3 1 3 10 376 0 253 302 270 295 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_3_10) (fun _ => v3_1_2_10) (fun _ => v3_1_3_9) (fun _ => v2_2_3_10) (by decide)
theorem v3_1_4_9 : Floor4 α 3 1 4 9 352 :=
  floor4_step 3 1 4 9 352 0 233 270 256 275 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_4_9) (fun _ => v3_1_3_9) (fun _ => v3_1_4_8) (fun _ => v2_2_4_9) (by decide)
theorem v3_1_5_8 : Floor4 α 3 1 5 8 342 :=
  floor4_step 3 1 5 8 342 0 225 256 252 266 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_5_8) (fun _ => v3_1_4_8) (fun _ => v3_1_5_7) (fun _ => v2_2_5_8) (by decide)
theorem v3_1_6_7 : Floor4 α 3 1 6 7 339 :=
  floor4_step 3 1 6 7 339 0 223 252 252 262 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_6_7) (fun _ => v3_1_5_7) (fun _ => v3_1_6_6) (fun _ => v2_2_6_7) (by decide)
theorem v3_1_7_6 : Floor4 α 3 1 7 6 339 :=
  floor4_step 3 1 7 6 339 0 223 252 252 262 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_7_6) (fun _ => v3_1_6_6) (fun _ => v3_1_7_5) (fun _ => v2_2_7_6) (by decide)
theorem v3_1_8_5 : Floor4 α 3 1 8 5 342 :=
  floor4_step 3 1 8 5 342 0 225 252 256 266 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_8_5) (fun _ => v3_1_7_5) (fun _ => v3_1_8_4) (fun _ => v2_2_8_5) (by decide)
theorem v3_1_9_4 : Floor4 α 3 1 9 4 352 :=
  floor4_step 3 1 9 4 352 0 233 256 270 275 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_9_4) (fun _ => v3_1_8_4) (fun _ => v3_1_9_3) (fun _ => v2_2_9_4) (by decide)
theorem v3_1_10_3 : Floor4 α 3 1 10 3 376 :=
  floor4_step 3 1 10 3 376 0 253 270 302 295 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_10_3) (fun _ => v3_1_9_3) (fun _ => v3_1_10_2) (fun _ => v2_2_10_3) (by decide)
theorem v3_1_11_2 : Floor4 α 3 1 11 2 425 :=
  floor4_step 3 1 11 2 425 0 292 302 374 335 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_11_2) (fun _ => v3_1_10_2) (fun _ => v3_1_11_1) (fun _ => v2_2_11_2) (by decide)
theorem v3_1_12_1 : Floor4 α 3 1 12 1 524 :=
  floor4_step 3 1 12 1 524 0 369 374 519 414 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_12_1) (fun _ => v3_1_11_1) (fun _ => v3_1_12_0) (fun _ => v2_2_12_1) (by decide)
theorem v3_1_13_0 : Floor4 α 3 1 13 0 713 :=
  floor4_step 3 1 13 0 713 0 519 519 0 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_0_13_0) (fun _ => v3_1_12_0) (fun _ => floor_zero _) (fun _ => v2_2_13_0) (by decide)
theorem v3_2_0_12 : Floor4 α 3 2 0 12 713 :=
  floor4_step 3 2 0 12 713 0 519 0 519 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_0_12) (fun _ => floor_zero _) (fun _ => v3_2_0_11) (fun _ => v2_3_0_12) (by decide)
theorem v3_2_1_11 : Floor4 α 3 2 1 11 537 :=
  floor4_step 3 2 1 11 537 0 374 519 386 423 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_1_11) (fun _ => v3_2_0_11) (fun _ => v3_2_1_10) (fun _ => v2_3_1_11) (by decide)
theorem v3_2_2_10 : Floor4 α 3 2 2 10 450 :=
  floor4_step 3 2 2 10 450 0 302 386 326 352 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_2_10) (fun _ => v3_2_1_10) (fun _ => v3_2_2_9) (fun _ => v2_3_2_10) (by decide)
theorem v3_2_3_9 : Floor4 α 3 2 3 9 409 :=
  floor4_step 3 2 3 9 409 0 270 326 301 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_3_9) (fun _ => v3_2_2_9) (fun _ => v3_2_3_8) (fun _ => v2_3_3_9) (by decide)
theorem v3_2_4_8 : Floor4 α 3 2 4 8 394 :=
  floor4_step 3 2 4 8 394 0 256 301 295 304 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_4_8) (fun _ => v3_2_3_8) (fun _ => v3_2_4_7) (fun _ => v2_3_4_8) (by decide)
theorem v3_2_5_7 : Floor4 α 3 2 5 7 389 :=
  floor4_step 3 2 5 7 389 0 252 295 294 299 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_5_7) (fun _ => v3_2_4_7) (fun _ => v3_2_5_6) (fun _ => v2_3_5_7) (by decide)
theorem v3_2_6_6 : Floor4 α 3 2 6 6 388 :=
  floor4_step 3 2 6 6 388 0 252 294 294 298 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_6_6) (fun _ => v3_2_5_6) (fun _ => v3_2_6_5) (fun _ => v2_3_6_6) (by decide)
theorem v3_2_7_5 : Floor4 α 3 2 7 5 389 :=
  floor4_step 3 2 7 5 389 0 252 294 295 299 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_7_5) (fun _ => v3_2_6_5) (fun _ => v3_2_7_4) (fun _ => v2_3_7_5) (by decide)
theorem v3_2_8_4 : Floor4 α 3 2 8 4 394 :=
  floor4_step 3 2 8 4 394 0 256 295 301 304 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_8_4) (fun _ => v3_2_7_4) (fun _ => v3_2_8_3) (fun _ => v2_3_8_4) (by decide)
theorem v3_2_9_3 : Floor4 α 3 2 9 3 409 :=
  floor4_step 3 2 9 3 409 0 270 301 326 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_9_3) (fun _ => v3_2_8_3) (fun _ => v3_2_9_2) (fun _ => v2_3_9_3) (by decide)
theorem v3_2_10_2 : Floor4 α 3 2 10 2 450 :=
  floor4_step 3 2 10 2 450 0 302 326 386 352 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_10_2) (fun _ => v3_2_9_2) (fun _ => v3_2_10_1) (fun _ => v2_3_10_2) (by decide)
theorem v3_2_11_1 : Floor4 α 3 2 11 1 537 :=
  floor4_step 3 2 11 1 537 0 374 386 519 423 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_11_1) (fun _ => v3_2_10_1) (fun _ => v3_2_11_0) (fun _ => v2_3_11_1) (by decide)
theorem v3_2_12_0 : Floor4 α 3 2 12 0 713 :=
  floor4_step 3 2 12 0 713 0 519 519 0 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_1_12_0) (fun _ => v3_2_11_0) (fun _ => floor_zero _) (fun _ => v2_3_12_0) (by decide)
theorem v3_3_0_11 : Floor4 α 3 3 0 11 713 :=
  floor4_step 3 3 0 11 713 0 519 0 519 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_0_11) (fun _ => floor_zero _) (fun _ => v3_3_0_10) (fun _ => v2_4_0_11) (by decide)
theorem v3_3_1_10 : Floor4 α 3 3 1 10 556 :=
  floor4_step 3 3 1 10 556 0 386 519 403 438 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_1_10) (fun _ => v3_3_0_10) (fun _ => v3_3_1_9) (fun _ => v2_4_1_10) (by decide)
theorem v3_3_2_9 : Floor4 α 3 3 2 9 485 :=
  floor4_step 3 3 2 9 485 0 326 403 358 378 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_2_9) (fun _ => v3_3_1_9) (fun _ => v3_3_2_8) (fun _ => v2_4_2_9) (by decide)
theorem v3_3_3_8 : Floor4 α 3 3 3 8 458 :=
  floor4_step 3 3 3 8 458 0 301 358 345 355 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_3_8) (fun _ => v3_3_2_8) (fun _ => v3_3_3_7) (fun _ => v2_4_3_8) (by decide)
theorem v3_3_4_7 : Floor4 α 3 3 4 7 452 :=
  floor4_step 3 3 4 7 452 0 295 345 345 348 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_4_7) (fun _ => v3_3_3_7) (fun _ => v3_3_4_6) (fun _ => v2_4_4_7) (by decide)
theorem v3_3_5_6 : Floor4 α 3 3 5 6 452 :=
  floor4_step 3 3 5 6 452 0 294 345 347 347 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_5_6) (fun _ => v3_3_4_6) (fun _ => v3_3_5_5) (fun _ => v2_4_5_6) (by decide)
theorem v3_3_6_5 : Floor4 α 3 3 6 5 452 :=
  floor4_step 3 3 6 5 452 0 294 347 345 347 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_6_5) (fun _ => v3_3_5_5) (fun _ => v3_3_6_4) (fun _ => v2_4_6_5) (by decide)
theorem v3_3_7_4 : Floor4 α 3 3 7 4 452 :=
  floor4_step 3 3 7 4 452 0 295 345 345 348 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_7_4) (fun _ => v3_3_6_4) (fun _ => v3_3_7_3) (fun _ => v2_4_7_4) (by decide)
theorem v3_3_8_3 : Floor4 α 3 3 8 3 458 :=
  floor4_step 3 3 8 3 458 0 301 345 358 355 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_8_3) (fun _ => v3_3_7_3) (fun _ => v3_3_8_2) (fun _ => v2_4_8_3) (by decide)
theorem v3_3_9_2 : Floor4 α 3 3 9 2 485 :=
  floor4_step 3 3 9 2 485 0 326 358 403 378 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_9_2) (fun _ => v3_3_8_2) (fun _ => v3_3_9_1) (fun _ => v2_4_9_2) (by decide)
theorem v3_3_10_1 : Floor4 α 3 3 10 1 556 :=
  floor4_step 3 3 10 1 556 0 386 403 519 438 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_10_1) (fun _ => v3_3_9_1) (fun _ => v3_3_10_0) (fun _ => v2_4_10_1) (by decide)
theorem v3_3_11_0 : Floor4 α 3 3 11 0 713 :=
  floor4_step 3 3 11 0 713 0 519 519 0 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_2_11_0) (fun _ => v3_3_10_0) (fun _ => floor_zero _) (fun _ => v2_4_11_0) (by decide)
theorem v3_4_0_10 : Floor4 α 3 4 0 10 713 :=
  floor4_step 3 4 0 10 713 0 519 0 519 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_0_10) (fun _ => floor_zero _) (fun _ => v3_4_0_9) (fun _ => v2_5_0_10) (by decide)
theorem v3_4_1_9 : Floor4 α 3 4 1 9 579 :=
  floor4_step 3 4 1 9 579 0 403 519 424 456 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_1_9) (fun _ => v3_4_0_9) (fun _ => v3_4_1_8) (fun _ => v2_5_1_9) (by decide)
theorem v3_4_2_8 : Floor4 α 3 4 2 8 529 :=
  floor4_step 3 4 2 8 529 0 358 424 396 413 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_2_8) (fun _ => v3_4_1_8) (fun _ => v3_4_2_7) (fun _ => v2_5_2_8) (by decide)
theorem v3_4_3_7 : Floor4 α 3 4 3 7 516 :=
  floor4_step 3 4 3 7 516 0 345 396 394 400 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_3_7) (fun _ => v3_4_2_7) (fun _ => v3_4_3_6) (fun _ => v2_5_3_7) (by decide)
theorem v3_4_4_6 : Floor4 α 3 4 4 6 517 :=
  floor4_step 3 4 4 6 517 0 345 394 398 400 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_4_6) (fun _ => v3_4_3_6) (fun _ => v3_4_4_5) (fun _ => v2_5_4_6) (by decide)
theorem v3_4_5_5 : Floor4 α 3 4 5 5 519 :=
  floor4_step 3 4 5 5 519 0 347 398 398 401 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_5_5) (fun _ => v3_4_4_5) (fun _ => v3_4_5_4) (fun _ => v2_5_5_5) (by decide)
theorem v3_4_6_4 : Floor4 α 3 4 6 4 517 :=
  floor4_step 3 4 6 4 517 0 345 398 394 400 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_6_4) (fun _ => v3_4_5_4) (fun _ => v3_4_6_3) (fun _ => v2_5_6_4) (by decide)
theorem v3_4_7_3 : Floor4 α 3 4 7 3 516 :=
  floor4_step 3 4 7 3 516 0 345 394 396 400 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_7_3) (fun _ => v3_4_6_3) (fun _ => v3_4_7_2) (fun _ => v2_5_7_3) (by decide)
theorem v3_4_8_2 : Floor4 α 3 4 8 2 529 :=
  floor4_step 3 4 8 2 529 0 358 396 424 413 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_8_2) (fun _ => v3_4_7_2) (fun _ => v3_4_8_1) (fun _ => v2_5_8_2) (by decide)
theorem v3_4_9_1 : Floor4 α 3 4 9 1 579 :=
  floor4_step 3 4 9 1 579 0 403 424 519 456 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_9_1) (fun _ => v3_4_8_1) (fun _ => v3_4_9_0) (fun _ => v2_5_9_1) (by decide)
theorem v3_4_10_0 : Floor4 α 3 4 10 0 713 :=
  floor4_step 3 4 10 0 713 0 519 519 0 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_3_10_0) (fun _ => v3_4_9_0) (fun _ => floor_zero _) (fun _ => v2_5_10_0) (by decide)
theorem v3_5_0_9 : Floor4 α 3 5 0 9 713 :=
  floor4_step 3 5 0 9 713 0 519 0 519 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_0_9) (fun _ => floor_zero _) (fun _ => v3_5_0_8) (fun _ => v2_6_0_9) (by decide)
theorem v3_5_1_8 : Floor4 α 3 5 1 8 606 :=
  floor4_step 3 5 1 8 606 0 424 519 447 479 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_1_8) (fun _ => v3_5_0_8) (fun _ => v3_5_1_7) (fun _ => v2_6_1_8) (by decide)
theorem v3_5_2_7 : Floor4 α 3 5 2 7 575 :=
  floor4_step 3 5 2 7 575 0 396 447 435 451 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_2_7) (fun _ => v3_5_1_7) (fun _ => v3_5_2_6) (fun _ => v2_6_2_7) (by decide)
theorem v3_5_3_6 : Floor4 α 3 5 3 6 575 :=
  floor4_step 3 5 3 6 575 0 394 435 441 449 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_3_6) (fun _ => v3_5_2_6) (fun _ => v3_5_3_5) (fun _ => v2_6_3_6) (by decide)
theorem v3_5_4_5 : Floor4 α 3 5 4 5 580 :=
  floor4_step 3 5 4 5 580 0 398 441 445 453 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_4_5) (fun _ => v3_5_3_5) (fun _ => v3_5_4_4) (fun _ => v2_6_4_5) (by decide)
theorem v3_5_5_4 : Floor4 α 3 5 5 4 580 :=
  floor4_step 3 5 5 4 580 0 398 445 441 453 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_5_4) (fun _ => v3_5_4_4) (fun _ => v3_5_5_3) (fun _ => v2_6_5_4) (by decide)
theorem v3_5_6_3 : Floor4 α 3 5 6 3 575 :=
  floor4_step 3 5 6 3 575 0 394 441 435 449 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_6_3) (fun _ => v3_5_5_3) (fun _ => v3_5_6_2) (fun _ => v2_6_6_3) (by decide)
theorem v3_5_7_2 : Floor4 α 3 5 7 2 575 :=
  floor4_step 3 5 7 2 575 0 396 435 447 451 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_7_2) (fun _ => v3_5_6_2) (fun _ => v3_5_7_1) (fun _ => v2_6_7_2) (by decide)
theorem v3_5_8_1 : Floor4 α 3 5 8 1 606 :=
  floor4_step 3 5 8 1 606 0 424 447 519 479 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_8_1) (fun _ => v3_5_7_1) (fun _ => v3_5_8_0) (fun _ => v2_6_8_1) (by decide)
theorem v3_5_9_0 : Floor4 α 3 5 9 0 713 :=
  floor4_step 3 5 9 0 713 0 519 519 0 570 (by decide)
    (fun _ => floor_zero _) (fun _ => v3_4_9_0) (fun _ => v3_5_8_0) (fun _ => floor_zero _) (fun _ => v2_6_9_0) (by decide)
theorem v4_0_0_12 : Floor4 α 4 0 0 12 652 :=
  floor4_step 4 0 0 12 652 0 0 0 468 519 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_11) (fun _ => v3_1_0_12) (by decide)
theorem v4_0_1_11 : Floor4 α 4 0 1 11 477 :=
  floor4_step 4 0 1 11 477 0 0 468 335 374 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_0_11) (fun _ => v4_0_1_10) (fun _ => v3_1_1_11) (by decide)
theorem v4_0_2_10 : Floor4 α 4 0 2 10 390 :=
  floor4_step 4 0 2 10 390 0 0 335 275 302 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_1_10) (fun _ => v4_0_2_9) (fun _ => v3_1_2_10) (by decide)
theorem v4_0_3_9 : Floor4 α 4 0 3 9 350 :=
  floor4_step 4 0 3 9 350 0 0 275 251 270 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_2_9) (fun _ => v4_0_3_8) (fun _ => v3_1_3_9) (by decide)
theorem v4_0_4_8 : Floor4 α 4 0 4 8 335 :=
  floor4_step 4 0 4 8 335 0 0 251 245 256 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_3_8) (fun _ => v4_0_4_7) (fun _ => v3_1_4_8) (by decide)
theorem v4_0_5_7 : Floor4 α 4 0 5 7 331 :=
  floor4_step 4 0 5 7 331 0 0 245 245 252 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_4_7) (fun _ => v4_0_5_6) (fun _ => v3_1_5_7) (by decide)
theorem v4_0_6_6 : Floor4 α 4 0 6 6 331 :=
  floor4_step 4 0 6 6 331 0 0 245 245 252 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_5_6) (fun _ => v4_0_6_5) (fun _ => v3_1_6_6) (by decide)
theorem v4_0_7_5 : Floor4 α 4 0 7 5 331 :=
  floor4_step 4 0 7 5 331 0 0 245 245 252 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_6_5) (fun _ => v4_0_7_4) (fun _ => v3_1_7_5) (by decide)
theorem v4_0_8_4 : Floor4 α 4 0 8 4 335 :=
  floor4_step 4 0 8 4 335 0 0 245 251 256 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_7_4) (fun _ => v4_0_8_3) (fun _ => v3_1_8_4) (by decide)
theorem v4_0_9_3 : Floor4 α 4 0 9 3 350 :=
  floor4_step 4 0 9 3 350 0 0 251 275 270 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_8_3) (fun _ => v4_0_9_2) (fun _ => v3_1_9_3) (by decide)
theorem v4_0_10_2 : Floor4 α 4 0 10 2 390 :=
  floor4_step 4 0 10 2 390 0 0 275 335 302 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_9_2) (fun _ => v4_0_10_1) (fun _ => v3_1_10_2) (by decide)
theorem v4_0_11_1 : Floor4 α 4 0 11 1 477 :=
  floor4_step 4 0 11 1 477 0 0 335 468 374 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_10_1) (fun _ => v4_0_11_0) (fun _ => v3_1_11_1) (by decide)
theorem v4_0_12_0 : Floor4 α 4 0 12 0 652 :=
  floor4_step 4 0 12 0 652 0 0 468 0 519 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v4_0_11_0) (fun _ => floor_zero _) (fun _ => v3_1_12_0) (by decide)
theorem v4_1_0_11 : Floor4 α 4 1 0 11 652 :=
  floor4_step 4 1 0 11 652 0 468 0 468 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_0_11) (fun _ => floor_zero _) (fun _ => v4_1_0_10) (fun _ => v3_2_0_11) (by decide)
theorem v4_1_1_10 : Floor4 α 4 1 1 10 495 :=
  floor4_step 4 1 1 10 495 0 335 468 352 386 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_1_10) (fun _ => v4_1_0_10) (fun _ => v4_1_1_9) (fun _ => v3_2_1_10) (by decide)
theorem v4_1_2_9 : Floor4 α 4 1 2 9 423 :=
  floor4_step 4 1 2 9 423 0 275 352 305 326 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_2_9) (fun _ => v4_1_1_9) (fun _ => v4_1_2_8) (fun _ => v3_2_2_9) (by decide)
theorem v4_1_3_8 : Floor4 α 4 1 3 8 394 :=
  floor4_step 4 1 3 8 394 0 251 305 291 301 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_3_8) (fun _ => v4_1_2_8) (fun _ => v4_1_3_7) (fun _ => v3_2_3_8) (by decide)
theorem v4_1_4_7 : Floor4 α 4 1 4 7 388 :=
  floor4_step 4 1 4 7 388 0 245 291 292 295 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_4_7) (fun _ => v4_1_3_7) (fun _ => v4_1_4_6) (fun _ => v3_2_4_7) (by decide)
theorem v4_1_5_6 : Floor4 α 4 1 5 6 388 :=
  floor4_step 4 1 5 6 388 0 245 292 293 294 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_5_6) (fun _ => v4_1_4_6) (fun _ => v4_1_5_5) (fun _ => v3_2_5_6) (by decide)
theorem v4_1_6_5 : Floor4 α 4 1 6 5 388 :=
  floor4_step 4 1 6 5 388 0 245 293 292 294 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_6_5) (fun _ => v4_1_5_5) (fun _ => v4_1_6_4) (fun _ => v3_2_6_5) (by decide)
theorem v4_1_7_4 : Floor4 α 4 1 7 4 388 :=
  floor4_step 4 1 7 4 388 0 245 292 291 295 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_7_4) (fun _ => v4_1_6_4) (fun _ => v4_1_7_3) (fun _ => v3_2_7_4) (by decide)
theorem v4_1_8_3 : Floor4 α 4 1 8 3 394 :=
  floor4_step 4 1 8 3 394 0 251 291 305 301 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_8_3) (fun _ => v4_1_7_3) (fun _ => v4_1_8_2) (fun _ => v3_2_8_3) (by decide)
theorem v4_1_9_2 : Floor4 α 4 1 9 2 423 :=
  floor4_step 4 1 9 2 423 0 275 305 352 326 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_9_2) (fun _ => v4_1_8_2) (fun _ => v4_1_9_1) (fun _ => v3_2_9_2) (by decide)
theorem v4_1_10_1 : Floor4 α 4 1 10 1 495 :=
  floor4_step 4 1 10 1 495 0 335 352 468 386 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_10_1) (fun _ => v4_1_9_1) (fun _ => v4_1_10_0) (fun _ => v3_2_10_1) (by decide)
theorem v4_1_11_0 : Floor4 α 4 1 11 0 652 :=
  floor4_step 4 1 11 0 652 0 468 468 0 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_0_11_0) (fun _ => v4_1_10_0) (fun _ => floor_zero _) (fun _ => v3_2_11_0) (by decide)
theorem v4_2_0_10 : Floor4 α 4 2 0 10 652 :=
  floor4_step 4 2 0 10 652 0 468 0 468 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_0_10) (fun _ => floor_zero _) (fun _ => v4_2_0_9) (fun _ => v3_3_0_10) (by decide)
theorem v4_2_1_9 : Floor4 α 4 2 1 9 516 :=
  floor4_step 4 2 1 9 516 0 352 468 371 403 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_1_9) (fun _ => v4_2_0_9) (fun _ => v4_2_1_8) (fun _ => v3_3_1_9) (by decide)
theorem v4_2_2_8 : Floor4 α 4 2 2 8 463 :=
  floor4_step 4 2 2 8 463 0 305 371 341 358 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_2_8) (fun _ => v4_2_1_8) (fun _ => v4_2_2_7) (fun _ => v3_3_2_8) (by decide)
theorem v4_2_3_7 : Floor4 α 4 2 3 7 450 :=
  floor4_step 4 2 3 7 450 0 291 341 339 345 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_3_7) (fun _ => v4_2_2_7) (fun _ => v4_2_3_6) (fun _ => v3_3_3_7) (by decide)
theorem v4_2_4_6 : Floor4 α 4 2 4 6 451 :=
  floor4_step 4 2 4 6 451 0 292 339 344 345 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_4_6) (fun _ => v4_2_3_6) (fun _ => v4_2_4_5) (fun _ => v3_3_4_6) (by decide)
theorem v4_2_5_5 : Floor4 α 4 2 5 5 454 :=
  floor4_step 4 2 5 5 454 0 293 344 344 347 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_5_5) (fun _ => v4_2_4_5) (fun _ => v4_2_5_4) (fun _ => v3_3_5_5) (by decide)
theorem v4_2_6_4 : Floor4 α 4 2 6 4 451 :=
  floor4_step 4 2 6 4 451 0 292 344 339 345 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_6_4) (fun _ => v4_2_5_4) (fun _ => v4_2_6_3) (fun _ => v3_3_6_4) (by decide)
theorem v4_2_7_3 : Floor4 α 4 2 7 3 450 :=
  floor4_step 4 2 7 3 450 0 291 339 341 345 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_7_3) (fun _ => v4_2_6_3) (fun _ => v4_2_7_2) (fun _ => v3_3_7_3) (by decide)
theorem v4_2_8_2 : Floor4 α 4 2 8 2 463 :=
  floor4_step 4 2 8 2 463 0 305 341 371 358 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_8_2) (fun _ => v4_2_7_2) (fun _ => v4_2_8_1) (fun _ => v3_3_8_2) (by decide)
theorem v4_2_9_1 : Floor4 α 4 2 9 1 516 :=
  floor4_step 4 2 9 1 516 0 352 371 468 403 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_9_1) (fun _ => v4_2_8_1) (fun _ => v4_2_9_0) (fun _ => v3_3_9_1) (by decide)
theorem v4_2_10_0 : Floor4 α 4 2 10 0 652 :=
  floor4_step 4 2 10 0 652 0 468 468 0 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_1_10_0) (fun _ => v4_2_9_0) (fun _ => floor_zero _) (fun _ => v3_3_10_0) (by decide)
theorem v4_3_0_9 : Floor4 α 4 3 0 9 652 :=
  floor4_step 4 3 0 9 652 0 468 0 468 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_0_9) (fun _ => floor_zero _) (fun _ => v4_3_0_8) (fun _ => v3_4_0_9) (by decide)
theorem v4_3_1_8 : Floor4 α 4 3 1 8 542 :=
  floor4_step 4 3 1 8 542 0 371 468 393 424 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_1_8) (fun _ => v4_3_0_8) (fun _ => v4_3_1_7) (fun _ => v3_4_1_8) (by decide)
theorem v4_3_2_7 : Floor4 α 4 3 2 7 510 :=
  floor4_step 4 3 2 7 510 0 341 393 381 396 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_2_7) (fun _ => v4_3_1_7) (fun _ => v4_3_2_6) (fun _ => v3_4_2_7) (by decide)
theorem v4_3_3_6 : Floor4 α 4 3 3 6 509 :=
  floor4_step 4 3 3 6 509 0 339 381 386 394 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_3_6) (fun _ => v4_3_2_6) (fun _ => v4_3_3_5) (fun _ => v3_4_3_6) (by decide)
theorem v4_3_4_5 : Floor4 α 4 3 4 5 514 :=
  floor4_step 4 3 4 5 514 0 344 386 390 398 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_4_5) (fun _ => v4_3_3_5) (fun _ => v4_3_4_4) (fun _ => v3_4_4_5) (by decide)
theorem v4_3_5_4 : Floor4 α 4 3 5 4 514 :=
  floor4_step 4 3 5 4 514 0 344 390 386 398 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_5_4) (fun _ => v4_3_4_4) (fun _ => v4_3_5_3) (fun _ => v3_4_5_4) (by decide)
theorem v4_3_6_3 : Floor4 α 4 3 6 3 509 :=
  floor4_step 4 3 6 3 509 0 339 386 381 394 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_6_3) (fun _ => v4_3_5_3) (fun _ => v4_3_6_2) (fun _ => v3_4_6_3) (by decide)
theorem v4_3_7_2 : Floor4 α 4 3 7 2 510 :=
  floor4_step 4 3 7 2 510 0 341 381 393 396 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_7_2) (fun _ => v4_3_6_2) (fun _ => v4_3_7_1) (fun _ => v3_4_7_2) (by decide)
theorem v4_3_8_1 : Floor4 α 4 3 8 1 542 :=
  floor4_step 4 3 8 1 542 0 371 393 468 424 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_8_1) (fun _ => v4_3_7_1) (fun _ => v4_3_8_0) (fun _ => v3_4_8_1) (by decide)
theorem v4_3_9_0 : Floor4 α 4 3 9 0 652 :=
  floor4_step 4 3 9 0 652 0 468 468 0 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_2_9_0) (fun _ => v4_3_8_0) (fun _ => floor_zero _) (fun _ => v3_4_9_0) (by decide)
theorem v4_4_0_8 : Floor4 α 4 4 0 8 652 :=
  floor4_step 4 4 0 8 652 0 468 0 468 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_0_8) (fun _ => floor_zero _) (fun _ => v4_4_0_7) (fun _ => v3_5_0_8) (by decide)
theorem v4_4_1_7 : Floor4 α 4 4 1 7 569 :=
  floor4_step 4 4 1 7 569 0 393 468 417 447 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_1_7) (fun _ => v4_4_0_7) (fun _ => v4_4_1_6) (fun _ => v3_5_1_7) (by decide)
theorem v4_4_2_6 : Floor4 α 4 4 2 6 556 :=
  floor4_step 4 4 2 6 556 0 381 417 417 435 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_2_6) (fun _ => v4_4_1_6) (fun _ => v4_4_2_5) (fun _ => v3_5_2_6) (by decide)
theorem v4_4_3_5 : Floor4 α 4 4 3 5 564 :=
  floor4_step 4 4 3 5 564 0 386 417 425 441 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_3_5) (fun _ => v4_4_2_5) (fun _ => v4_4_3_4) (fun _ => v3_5_3_5) (by decide)
theorem v4_4_4_4 : Floor4 α 4 4 4 4 568 :=
  floor4_step 4 4 4 4 568 0 390 425 425 445 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_4_4) (fun _ => v4_4_3_4) (fun _ => v4_4_4_3) (fun _ => v3_5_4_4) (by decide)
theorem v4_4_5_3 : Floor4 α 4 4 5 3 564 :=
  floor4_step 4 4 5 3 564 0 386 425 417 441 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_5_3) (fun _ => v4_4_4_3) (fun _ => v4_4_5_2) (fun _ => v3_5_5_3) (by decide)
theorem v4_4_6_2 : Floor4 α 4 4 6 2 556 :=
  floor4_step 4 4 6 2 556 0 381 417 417 435 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_6_2) (fun _ => v4_4_5_2) (fun _ => v4_4_6_1) (fun _ => v3_5_6_2) (by decide)
theorem v4_4_7_1 : Floor4 α 4 4 7 1 569 :=
  floor4_step 4 4 7 1 569 0 393 417 468 447 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_7_1) (fun _ => v4_4_6_1) (fun _ => v4_4_7_0) (fun _ => v3_5_7_1) (by decide)
theorem v4_4_8_0 : Floor4 α 4 4 8 0 652 :=
  floor4_step 4 4 8 0 652 0 468 468 0 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_3_8_0) (fun _ => v4_4_7_0) (fun _ => floor_zero _) (fun _ => v3_5_8_0) (by decide)
theorem v4_5_0_7 : Floor4 α 4 5 0 7 652 :=
  floor4_step 4 5 0 7 652 0 468 0 468 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_0_7) (fun _ => floor_zero _) (fun _ => v4_5_0_6) (fun _ => v3_6_0_7) (by decide)
theorem v4_5_1_6 : Floor4 α 4 5 1 6 597 :=
  floor4_step 4 5 1 6 597 0 417 468 438 470 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_1_6) (fun _ => v4_5_0_6) (fun _ => v4_5_1_5) (fun _ => v3_6_1_6) (by decide)
theorem v4_5_2_5 : Floor4 α 4 5 2 5 597 :=
  floor4_step 4 5 2 5 597 0 417 438 445 471 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_2_5) (fun _ => v4_5_1_5) (fun _ => v4_5_2_4) (fun _ => v3_6_2_5) (by decide)
theorem v4_5_3_4 : Floor4 α 4 5 3 4 607 :=
  floor4_step 4 5 3 4 607 0 425 445 451 479 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_3_4) (fun _ => v4_5_2_4) (fun _ => v4_5_3_3) (fun _ => v3_6_3_4) (by decide)
theorem v4_5_4_3 : Floor4 α 4 5 4 3 607 :=
  floor4_step 4 5 4 3 607 0 425 451 445 479 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_4_3) (fun _ => v4_5_3_3) (fun _ => v4_5_4_2) (fun _ => v3_6_4_3) (by decide)
theorem v4_5_5_2 : Floor4 α 4 5 5 2 597 :=
  floor4_step 4 5 5 2 597 0 417 445 438 471 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_5_2) (fun _ => v4_5_4_2) (fun _ => v4_5_5_1) (fun _ => v3_6_5_2) (by decide)
theorem v4_5_6_1 : Floor4 α 4 5 6 1 597 :=
  floor4_step 4 5 6 1 597 0 417 438 468 470 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_6_1) (fun _ => v4_5_5_1) (fun _ => v4_5_6_0) (fun _ => v3_6_6_1) (by decide)
theorem v4_5_7_0 : Floor4 α 4 5 7 0 652 :=
  floor4_step 4 5 7 0 652 0 468 468 0 519 (by decide)
    (fun _ => floor_zero _) (fun _ => v4_4_7_0) (fun _ => v4_5_6_0) (fun _ => floor_zero _) (fun _ => v3_6_7_0) (by decide)
theorem v5_0_0_10 : Floor4 α 5 0 0 10 590 :=
  floor4_step 5 0 0 10 590 0 0 0 417 468 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_9) (fun _ => v4_1_0_10) (by decide)
theorem v5_0_1_9 : Floor4 α 5 0 1 9 456 :=
  floor4_step 5 0 1 9 456 0 0 417 321 352 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_0_9) (fun _ => v5_0_1_8) (fun _ => v4_1_1_9) (by decide)
theorem v5_0_2_8 : Floor4 α 5 0 2 8 401 :=
  floor4_step 5 0 2 8 401 0 0 321 289 305 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_1_8) (fun _ => v5_0_2_7) (fun _ => v4_1_2_8) (by decide)
theorem v5_0_3_7 : Floor4 α 5 0 3 7 386 :=
  floor4_step 5 0 3 7 386 0 0 289 286 291 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_2_7) (fun _ => v5_0_3_6) (fun _ => v4_1_3_7) (by decide)
theorem v5_0_4_6 : Floor4 α 5 0 4 6 387 :=
  floor4_step 5 0 4 6 387 0 0 286 290 292 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_3_6) (fun _ => v5_0_4_5) (fun _ => v4_1_4_6) (by decide)
theorem v5_0_5_5 : Floor4 α 5 0 5 5 389 :=
  floor4_step 5 0 5 5 389 0 0 290 290 293 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_4_5) (fun _ => v5_0_5_4) (fun _ => v4_1_5_5) (by decide)
theorem v5_0_6_4 : Floor4 α 5 0 6 4 387 :=
  floor4_step 5 0 6 4 387 0 0 290 286 292 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_5_4) (fun _ => v5_0_6_3) (fun _ => v4_1_6_4) (by decide)
theorem v5_0_7_3 : Floor4 α 5 0 7 3 386 :=
  floor4_step 5 0 7 3 386 0 0 286 289 291 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_6_3) (fun _ => v5_0_7_2) (fun _ => v4_1_7_3) (by decide)
theorem v5_0_8_2 : Floor4 α 5 0 8 2 401 :=
  floor4_step 5 0 8 2 401 0 0 289 321 305 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_7_2) (fun _ => v5_0_8_1) (fun _ => v4_1_8_2) (by decide)
theorem v5_0_9_1 : Floor4 α 5 0 9 1 456 :=
  floor4_step 5 0 9 1 456 0 0 321 417 352 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_8_1) (fun _ => v5_0_9_0) (fun _ => v4_1_9_1) (by decide)
theorem v5_0_10_0 : Floor4 α 5 0 10 0 590 :=
  floor4_step 5 0 10 0 590 0 0 417 0 468 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v5_0_9_0) (fun _ => floor_zero _) (fun _ => v4_1_10_0) (by decide)
theorem v5_1_0_9 : Floor4 α 5 1 0 9 590 :=
  floor4_step 5 1 0 9 590 0 417 0 417 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_0_9) (fun _ => floor_zero _) (fun _ => v5_1_0_8) (fun _ => v4_2_0_9) (by decide)
theorem v5_1_1_8 : Floor4 α 5 1 1 8 479 :=
  floor4_step 5 1 1 8 479 0 321 417 342 371 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_1_8) (fun _ => v5_1_0_8) (fun _ => v5_1_1_7) (fun _ => v4_2_1_8) (by decide)
theorem v5_1_2_7 : Floor4 α 5 1 2 7 445 :=
  floor4_step 5 1 2 7 445 0 289 342 327 341 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_2_7) (fun _ => v5_1_1_7) (fun _ => v5_1_2_6) (fun _ => v4_2_2_7) (by decide)
theorem v5_1_3_6 : Floor4 α 5 1 3 6 444 :=
  floor4_step 5 1 3 6 444 0 286 327 333 339 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_3_6) (fun _ => v5_1_2_6) (fun _ => v5_1_3_5) (fun _ => v4_2_3_6) (by decide)
theorem v5_1_4_5 : Floor4 α 5 1 4 5 450 :=
  floor4_step 5 1 4 5 450 0 290 333 337 344 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_4_5) (fun _ => v5_1_3_5) (fun _ => v5_1_4_4) (fun _ => v4_2_4_5) (by decide)
theorem v5_1_5_4 : Floor4 α 5 1 5 4 450 :=
  floor4_step 5 1 5 4 450 0 290 337 333 344 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_5_4) (fun _ => v5_1_4_4) (fun _ => v5_1_5_3) (fun _ => v4_2_5_4) (by decide)
theorem v5_1_6_3 : Floor4 α 5 1 6 3 444 :=
  floor4_step 5 1 6 3 444 0 286 333 327 339 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_6_3) (fun _ => v5_1_5_3) (fun _ => v5_1_6_2) (fun _ => v4_2_6_3) (by decide)
theorem v5_1_7_2 : Floor4 α 5 1 7 2 445 :=
  floor4_step 5 1 7 2 445 0 289 327 342 341 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_7_2) (fun _ => v5_1_6_2) (fun _ => v5_1_7_1) (fun _ => v4_2_7_2) (by decide)
theorem v5_1_8_1 : Floor4 α 5 1 8 1 479 :=
  floor4_step 5 1 8 1 479 0 321 342 417 371 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_8_1) (fun _ => v5_1_7_1) (fun _ => v5_1_8_0) (fun _ => v4_2_8_1) (by decide)
theorem v5_1_9_0 : Floor4 α 5 1 9 0 590 :=
  floor4_step 5 1 9 0 590 0 417 417 0 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_0_9_0) (fun _ => v5_1_8_0) (fun _ => floor_zero _) (fun _ => v4_2_9_0) (by decide)
theorem v5_2_0_8 : Floor4 α 5 2 0 8 590 :=
  floor4_step 5 2 0 8 590 0 417 0 417 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_0_8) (fun _ => floor_zero _) (fun _ => v5_2_0_7) (fun _ => v4_3_0_8) (by decide)
theorem v5_2_1_7 : Floor4 α 5 2 1 7 506 :=
  floor4_step 5 2 1 7 506 0 342 417 365 393 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_1_7) (fun _ => v5_2_0_7) (fun _ => v5_2_1_6) (fun _ => v4_3_1_7) (by decide)
theorem v5_2_2_6 : Floor4 α 5 2 2 6 492 :=
  floor4_step 5 2 2 6 492 0 327 365 364 381 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_2_6) (fun _ => v5_2_1_6) (fun _ => v5_2_2_5) (fun _ => v4_3_2_6) (by decide)
theorem v5_2_3_5 : Floor4 α 5 2 3 5 499 :=
  floor4_step 5 2 3 5 499 0 333 364 372 386 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_3_5) (fun _ => v5_2_2_5) (fun _ => v5_2_3_4) (fun _ => v4_3_3_5) (by decide)
theorem v5_2_4_4 : Floor4 α 5 2 4 4 504 :=
  floor4_step 5 2 4 4 504 0 337 372 372 390 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_4_4) (fun _ => v5_2_3_4) (fun _ => v5_2_4_3) (fun _ => v4_3_4_4) (by decide)
theorem v5_2_5_3 : Floor4 α 5 2 5 3 499 :=
  floor4_step 5 2 5 3 499 0 333 372 364 386 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_5_3) (fun _ => v5_2_4_3) (fun _ => v5_2_5_2) (fun _ => v4_3_5_3) (by decide)
theorem v5_2_6_2 : Floor4 α 5 2 6 2 492 :=
  floor4_step 5 2 6 2 492 0 327 364 365 381 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_6_2) (fun _ => v5_2_5_2) (fun _ => v5_2_6_1) (fun _ => v4_3_6_2) (by decide)
theorem v5_2_7_1 : Floor4 α 5 2 7 1 506 :=
  floor4_step 5 2 7 1 506 0 342 365 417 393 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_7_1) (fun _ => v5_2_6_1) (fun _ => v5_2_7_0) (fun _ => v4_3_7_1) (by decide)
theorem v5_2_8_0 : Floor4 α 5 2 8 0 590 :=
  floor4_step 5 2 8 0 590 0 417 417 0 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_1_8_0) (fun _ => v5_2_7_0) (fun _ => floor_zero _) (fun _ => v4_3_8_0) (by decide)
theorem v5_3_0_7 : Floor4 α 5 3 0 7 590 :=
  floor4_step 5 3 0 7 590 0 417 0 417 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_0_7) (fun _ => floor_zero _) (fun _ => v5_3_0_6) (fun _ => v4_4_0_7) (by decide)
theorem v5_3_1_6 : Floor4 α 5 3 1 6 534 :=
  floor4_step 5 3 1 6 534 0 365 417 386 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_1_6) (fun _ => v5_3_0_6) (fun _ => v5_3_1_5) (fun _ => v4_4_1_6) (by decide)
theorem v5_3_2_5 : Floor4 α 5 3 2 5 534 :=
  floor4_step 5 3 2 5 534 0 364 386 393 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_2_5) (fun _ => v5_3_1_5) (fun _ => v5_3_2_4) (fun _ => v4_4_2_5) (by decide)
theorem v5_3_3_4 : Floor4 α 5 3 3 4 543 :=
  floor4_step 5 3 3 4 543 0 372 393 397 425 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_3_4) (fun _ => v5_3_2_4) (fun _ => v5_3_3_3) (fun _ => v4_4_3_4) (by decide)
theorem v5_3_4_3 : Floor4 α 5 3 4 3 543 :=
  floor4_step 5 3 4 3 543 0 372 397 393 425 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_4_3) (fun _ => v5_3_3_3) (fun _ => v5_3_4_2) (fun _ => v4_4_4_3) (by decide)
theorem v5_3_5_2 : Floor4 α 5 3 5 2 534 :=
  floor4_step 5 3 5 2 534 0 364 393 386 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_5_2) (fun _ => v5_3_4_2) (fun _ => v5_3_5_1) (fun _ => v4_4_5_2) (by decide)
theorem v5_3_6_1 : Floor4 α 5 3 6 1 534 :=
  floor4_step 5 3 6 1 534 0 365 386 417 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_6_1) (fun _ => v5_3_5_1) (fun _ => v5_3_6_0) (fun _ => v4_4_6_1) (by decide)
theorem v5_3_7_0 : Floor4 α 5 3 7 0 590 :=
  floor4_step 5 3 7 0 590 0 417 417 0 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_2_7_0) (fun _ => v5_3_6_0) (fun _ => floor_zero _) (fun _ => v4_4_7_0) (by decide)
theorem v5_4_0_6 : Floor4 α 5 4 0 6 590 :=
  floor4_step 5 4 0 6 590 0 417 0 417 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_0_6) (fun _ => floor_zero _) (fun _ => v5_4_0_5) (fun _ => v4_5_0_6) (by decide)
theorem v5_4_1_5 : Floor4 α 5 4 1 5 557 :=
  floor4_step 5 4 1 5 557 0 386 417 402 438 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_1_5) (fun _ => v5_4_0_5) (fun _ => v5_4_1_4) (fun _ => v4_5_1_5) (by decide)
theorem v5_4_2_4 : Floor4 α 5 4 2 4 565 :=
  floor4_step 5 4 2 4 565 0 393 402 410 445 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_2_4) (fun _ => v5_4_1_4) (fun _ => v5_4_2_3) (fun _ => v4_5_2_4) (by decide)
theorem v5_4_3_3 : Floor4 α 5 4 3 3 571 :=
  floor4_step 5 4 3 3 571 0 397 410 410 451 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_3_3) (fun _ => v5_4_2_3) (fun _ => v5_4_3_2) (fun _ => v4_5_3_3) (by decide)
theorem v5_4_4_2 : Floor4 α 5 4 4 2 565 :=
  floor4_step 5 4 4 2 565 0 393 410 402 445 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_4_2) (fun _ => v5_4_3_2) (fun _ => v5_4_4_1) (fun _ => v4_5_4_2) (by decide)
theorem v5_4_5_1 : Floor4 α 5 4 5 1 557 :=
  floor4_step 5 4 5 1 557 0 386 402 417 438 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_5_1) (fun _ => v5_4_4_1) (fun _ => v5_4_5_0) (fun _ => v4_5_5_1) (by decide)
theorem v5_4_6_0 : Floor4 α 5 4 6 0 590 :=
  floor4_step 5 4 6 0 590 0 417 417 0 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_3_6_0) (fun _ => v5_4_5_0) (fun _ => floor_zero _) (fun _ => v4_5_6_0) (by decide)
theorem v5_5_0_5 : Floor4 α 5 5 0 5 590 :=
  floor4_step 5 5 0 5 590 0 417 0 417 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_0_5) (fun _ => floor_zero _) (fun _ => v5_5_0_4) (fun _ => v4_6_0_5) (by decide)
theorem v5_5_1_4 : Floor4 α 5 5 1 4 574 :=
  floor4_step 5 5 1 4 574 0 402 417 412 453 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_1_4) (fun _ => v5_5_0_4) (fun _ => v5_5_1_3) (fun _ => v4_6_1_4) (by decide)
theorem v5_5_2_3 : Floor4 α 5 5 2 3 583 :=
  floor4_step 5 5 2 3 583 0 410 412 417 462 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_2_3) (fun _ => v5_5_1_3) (fun _ => v5_5_2_2) (fun _ => v4_6_2_3) (by decide)
theorem v5_5_3_2 : Floor4 α 5 5 3 2 583 :=
  floor4_step 5 5 3 2 583 0 410 417 412 462 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_3_2) (fun _ => v5_5_2_2) (fun _ => v5_5_3_1) (fun _ => v4_6_3_2) (by decide)
theorem v5_5_4_1 : Floor4 α 5 5 4 1 574 :=
  floor4_step 5 5 4 1 574 0 402 412 417 453 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_4_1) (fun _ => v5_5_3_1) (fun _ => v5_5_4_0) (fun _ => v4_6_4_1) (by decide)
theorem v5_5_5_0 : Floor4 α 5 5 5 0 590 :=
  floor4_step 5 5 5 0 590 0 417 417 0 468 (by decide)
    (fun _ => floor_zero _) (fun _ => v5_4_5_0) (fun _ => v5_5_4_0) (fun _ => floor_zero _) (fun _ => v4_6_5_0) (by decide)
theorem v6_0_0_8 : Floor4 α 6 0 0 8 529 :=
  floor4_step 6 0 0 8 529 0 0 0 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_7) (fun _ => v5_1_0_8) (by decide)
theorem v6_0_1_7 : Floor4 α 6 0 1 7 445 :=
  floor4_step 6 0 1 7 445 0 0 366 315 342 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_0_7) (fun _ => v6_0_1_6) (fun _ => v5_1_1_7) (by decide)
theorem v6_0_2_6 : Floor4 α 6 0 2 6 429 :=
  floor4_step 6 0 2 6 429 0 0 315 312 327 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_1_6) (fun _ => v6_0_2_5) (fun _ => v5_1_2_6) (by decide)
theorem v6_0_3_5 : Floor4 α 6 0 3 5 436 :=
  floor4_step 6 0 3 5 436 0 0 312 320 333 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_2_5) (fun _ => v6_0_3_4) (fun _ => v5_1_3_5) (by decide)
theorem v6_0_4_4 : Floor4 α 6 0 4 4 441 :=
  floor4_step 6 0 4 4 441 0 0 320 320 337 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_3_4) (fun _ => v6_0_4_3) (fun _ => v5_1_4_4) (by decide)
theorem v6_0_5_3 : Floor4 α 6 0 5 3 436 :=
  floor4_step 6 0 5 3 436 0 0 320 312 333 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_4_3) (fun _ => v6_0_5_2) (fun _ => v5_1_5_3) (by decide)
theorem v6_0_6_2 : Floor4 α 6 0 6 2 429 :=
  floor4_step 6 0 6 2 429 0 0 312 315 327 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_5_2) (fun _ => v6_0_6_1) (fun _ => v5_1_6_2) (by decide)
theorem v6_0_7_1 : Floor4 α 6 0 7 1 445 :=
  floor4_step 6 0 7 1 445 0 0 315 366 342 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_6_1) (fun _ => v6_0_7_0) (fun _ => v5_1_7_1) (by decide)
theorem v6_0_8_0 : Floor4 α 6 0 8 0 529 :=
  floor4_step 6 0 8 0 529 0 0 366 0 417 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v6_0_7_0) (fun _ => floor_zero _) (fun _ => v5_1_8_0) (by decide)
theorem v6_1_0_7 : Floor4 α 6 1 0 7 529 :=
  floor4_step 6 1 0 7 529 0 366 0 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_0_7) (fun _ => floor_zero _) (fun _ => v6_1_0_6) (fun _ => v5_2_0_7) (by decide)
theorem v6_1_1_6 : Floor4 α 6 1 1 6 472 :=
  floor4_step 6 1 1 6 472 0 315 366 336 365 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_1_6) (fun _ => v6_1_0_6) (fun _ => v6_1_1_5) (fun _ => v5_2_1_6) (by decide)
theorem v6_1_2_5 : Floor4 α 6 1 2 5 471 :=
  floor4_step 6 1 2 5 471 0 312 336 341 364 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_2_5) (fun _ => v6_1_1_5) (fun _ => v6_1_2_4) (fun _ => v5_2_2_5) (by decide)
theorem v6_1_3_4 : Floor4 α 6 1 3 4 480 :=
  floor4_step 6 1 3 4 480 0 320 341 346 372 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_3_4) (fun _ => v6_1_2_4) (fun _ => v6_1_3_3) (fun _ => v5_2_3_4) (by decide)
theorem v6_1_4_3 : Floor4 α 6 1 4 3 480 :=
  floor4_step 6 1 4 3 480 0 320 346 341 372 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_4_3) (fun _ => v6_1_3_3) (fun _ => v6_1_4_2) (fun _ => v5_2_4_3) (by decide)
theorem v6_1_5_2 : Floor4 α 6 1 5 2 471 :=
  floor4_step 6 1 5 2 471 0 312 341 336 364 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_5_2) (fun _ => v6_1_4_2) (fun _ => v6_1_5_1) (fun _ => v5_2_5_2) (by decide)
theorem v6_1_6_1 : Floor4 α 6 1 6 1 472 :=
  floor4_step 6 1 6 1 472 0 315 336 366 365 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_6_1) (fun _ => v6_1_5_1) (fun _ => v6_1_6_0) (fun _ => v5_2_6_1) (by decide)
theorem v6_1_7_0 : Floor4 α 6 1 7 0 529 :=
  floor4_step 6 1 7 0 529 0 366 366 0 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_0_7_0) (fun _ => v6_1_6_0) (fun _ => floor_zero _) (fun _ => v5_2_7_0) (by decide)
theorem v6_2_0_6 : Floor4 α 6 2 0 6 529 :=
  floor4_step 6 2 0 6 529 0 366 0 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_0_6) (fun _ => floor_zero _) (fun _ => v6_2_0_5) (fun _ => v5_3_0_6) (by decide)
theorem v6_2_1_5 : Floor4 α 6 2 1 5 496 :=
  floor4_step 6 2 1 5 496 0 336 366 352 386 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_1_5) (fun _ => v6_2_0_5) (fun _ => v6_2_1_4) (fun _ => v5_3_1_5) (by decide)
theorem v6_2_2_4 : Floor4 α 6 2 2 4 503 :=
  floor4_step 6 2 2 4 503 0 341 352 359 393 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_2_4) (fun _ => v6_2_1_4) (fun _ => v6_2_2_3) (fun _ => v5_3_2_4) (by decide)
theorem v6_2_3_3 : Floor4 α 6 2 3 3 508 :=
  floor4_step 6 2 3 3 508 0 346 359 359 397 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_3_3) (fun _ => v6_2_2_3) (fun _ => v6_2_3_2) (fun _ => v5_3_3_3) (by decide)
theorem v6_2_4_2 : Floor4 α 6 2 4 2 503 :=
  floor4_step 6 2 4 2 503 0 341 359 352 393 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_4_2) (fun _ => v6_2_3_2) (fun _ => v6_2_4_1) (fun _ => v5_3_4_2) (by decide)
theorem v6_2_5_1 : Floor4 α 6 2 5 1 496 :=
  floor4_step 6 2 5 1 496 0 336 352 366 386 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_5_1) (fun _ => v6_2_4_1) (fun _ => v6_2_5_0) (fun _ => v5_3_5_1) (by decide)
theorem v6_2_6_0 : Floor4 α 6 2 6 0 529 :=
  floor4_step 6 2 6 0 529 0 366 366 0 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_1_6_0) (fun _ => v6_2_5_0) (fun _ => floor_zero _) (fun _ => v5_3_6_0) (by decide)
theorem v6_3_0_5 : Floor4 α 6 3 0 5 529 :=
  floor4_step 6 3 0 5 529 0 366 0 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_0_5) (fun _ => floor_zero _) (fun _ => v6_3_0_4) (fun _ => v5_4_0_5) (by decide)
theorem v6_3_1_4 : Floor4 α 6 3 1 4 513 :=
  floor4_step 6 3 1 4 513 0 352 366 362 402 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_1_4) (fun _ => v6_3_0_4) (fun _ => v6_3_1_3) (fun _ => v5_4_1_4) (by decide)
theorem v6_3_2_3 : Floor4 α 6 3 2 3 522 :=
  floor4_step 6 3 2 3 522 0 359 362 366 410 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_2_3) (fun _ => v6_3_1_3) (fun _ => v6_3_2_2) (fun _ => v5_4_2_3) (by decide)
theorem v6_3_3_2 : Floor4 α 6 3 3 2 522 :=
  floor4_step 6 3 3 2 522 0 359 366 362 410 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_3_2) (fun _ => v6_3_2_2) (fun _ => v6_3_3_1) (fun _ => v5_4_3_2) (by decide)
theorem v6_3_4_1 : Floor4 α 6 3 4 1 513 :=
  floor4_step 6 3 4 1 513 0 352 362 366 402 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_4_1) (fun _ => v6_3_3_1) (fun _ => v6_3_4_0) (fun _ => v5_4_4_1) (by decide)
theorem v6_3_5_0 : Floor4 α 6 3 5 0 529 :=
  floor4_step 6 3 5 0 529 0 366 366 0 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_2_5_0) (fun _ => v6_3_4_0) (fun _ => floor_zero _) (fun _ => v5_4_5_0) (by decide)
theorem v6_4_0_4 : Floor4 α 6 4 0 4 529 :=
  floor4_step 6 4 0 4 529 0 366 0 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_0_4) (fun _ => floor_zero _) (fun _ => v6_4_0_3) (fun _ => v5_5_0_4) (by decide)
theorem v6_4_1_3 : Floor4 α 6 4 1 3 524 :=
  floor4_step 6 4 1 3 524 0 362 366 366 412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_1_3) (fun _ => v6_4_0_3) (fun _ => v6_4_1_2) (fun _ => v5_5_1_3) (by decide)
theorem v6_4_2_2 : Floor4 α 6 4 2 2 529 :=
  floor4_step 6 4 2 2 529 0 366 366 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_2_2) (fun _ => v6_4_1_2) (fun _ => v6_4_2_1) (fun _ => v5_5_2_2) (by decide)
theorem v6_4_3_1 : Floor4 α 6 4 3 1 524 :=
  floor4_step 6 4 3 1 524 0 362 366 366 412 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_3_1) (fun _ => v6_4_2_1) (fun _ => v6_4_3_0) (fun _ => v5_5_3_1) (by decide)
theorem v6_4_4_0 : Floor4 α 6 4 4 0 529 :=
  floor4_step 6 4 4 0 529 0 366 366 0 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_3_4_0) (fun _ => v6_4_3_0) (fun _ => floor_zero _) (fun _ => v5_5_4_0) (by decide)
theorem v6_5_0_3 : Floor4 α 6 5 0 3 529 :=
  floor4_step 6 5 0 3 529 0 366 0 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_0_3) (fun _ => floor_zero _) (fun _ => v6_5_0_2) (fun _ => v5_6_0_3) (by decide)
theorem v6_5_1_2 : Floor4 α 6 5 1 2 529 :=
  floor4_step 6 5 1 2 529 0 366 366 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_1_2) (fun _ => v6_5_0_2) (fun _ => v6_5_1_1) (fun _ => v5_6_1_2) (by decide)
theorem v6_5_2_1 : Floor4 α 6 5 2 1 529 :=
  floor4_step 6 5 2 1 529 0 366 366 366 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_2_1) (fun _ => v6_5_1_1) (fun _ => v6_5_2_0) (fun _ => v5_6_2_1) (by decide)
theorem v6_5_3_0 : Floor4 α 6 5 3 0 529 :=
  floor4_step 6 5 3 0 529 0 366 366 0 417 (by decide)
    (fun _ => floor_zero _) (fun _ => v6_4_3_0) (fun _ => v6_5_2_0) (fun _ => floor_zero _) (fun _ => v5_6_3_0) (by decide)
theorem v7_0_0_6 : Floor4 α 7 0 0 6 469 :=
  floor4_step 7 0 0 6 469 0 0 0 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_5) (fun _ => v6_1_0_6) (by decide)
theorem v7_0_1_5 : Floor4 α 7 0 1 5 436 :=
  floor4_step 7 0 1 5 436 0 0 318 303 336 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_0_5) (fun _ => v7_0_1_4) (fun _ => v6_1_1_5) (by decide)
theorem v7_0_2_4 : Floor4 α 7 0 2 4 442 :=
  floor4_step 7 0 2 4 442 0 0 303 310 341 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_1_4) (fun _ => v7_0_2_3) (fun _ => v6_1_2_4) (by decide)
theorem v7_0_3_3 : Floor4 α 7 0 3 3 447 :=
  floor4_step 7 0 3 3 447 0 0 310 310 346 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_2_3) (fun _ => v7_0_3_2) (fun _ => v6_1_3_3) (by decide)
theorem v7_0_4_2 : Floor4 α 7 0 4 2 442 :=
  floor4_step 7 0 4 2 442 0 0 310 303 341 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_3_2) (fun _ => v7_0_4_1) (fun _ => v6_1_4_2) (by decide)
theorem v7_0_5_1 : Floor4 α 7 0 5 1 436 :=
  floor4_step 7 0 5 1 436 0 0 303 318 336 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_4_1) (fun _ => v7_0_5_0) (fun _ => v6_1_5_1) (by decide)
theorem v7_0_6_0 : Floor4 α 7 0 6 0 469 :=
  floor4_step 7 0 6 0 469 0 0 318 0 366 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_0_5_0) (fun _ => floor_zero _) (fun _ => v6_1_6_0) (by decide)
theorem v7_1_0_5 : Floor4 α 7 1 0 5 469 :=
  floor4_step 7 1 0 5 469 0 318 0 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_0_5) (fun _ => floor_zero _) (fun _ => v7_1_0_4) (fun _ => v6_2_0_5) (by decide)
theorem v7_1_1_4 : Floor4 α 7 1 1 4 454 :=
  floor4_step 7 1 1 4 454 0 303 318 314 352 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_1_4) (fun _ => v7_1_0_4) (fun _ => v7_1_1_3) (fun _ => v6_2_1_4) (by decide)
theorem v7_1_2_3 : Floor4 α 7 1 2 3 462 :=
  floor4_step 7 1 2 3 462 0 310 314 318 359 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_2_3) (fun _ => v7_1_1_3) (fun _ => v7_1_2_2) (fun _ => v6_2_2_3) (by decide)
theorem v7_1_3_2 : Floor4 α 7 1 3 2 462 :=
  floor4_step 7 1 3 2 462 0 310 318 314 359 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_3_2) (fun _ => v7_1_2_2) (fun _ => v7_1_3_1) (fun _ => v6_2_3_2) (by decide)
theorem v7_1_4_1 : Floor4 α 7 1 4 1 454 :=
  floor4_step 7 1 4 1 454 0 303 314 318 352 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_4_1) (fun _ => v7_1_3_1) (fun _ => v7_1_4_0) (fun _ => v6_2_4_1) (by decide)
theorem v7_1_5_0 : Floor4 α 7 1 5 0 469 :=
  floor4_step 7 1 5 0 469 0 318 318 0 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_0_5_0) (fun _ => v7_1_4_0) (fun _ => floor_zero _) (fun _ => v6_2_5_0) (by decide)
theorem v7_2_0_4 : Floor4 α 7 2 0 4 469 :=
  floor4_step 7 2 0 4 469 0 318 0 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_0_4) (fun _ => floor_zero _) (fun _ => v7_2_0_3) (fun _ => v6_3_0_4) (by decide)
theorem v7_2_1_3 : Floor4 α 7 2 1 3 465 :=
  floor4_step 7 2 1 3 465 0 314 318 318 362 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_1_3) (fun _ => v7_2_0_3) (fun _ => v7_2_1_2) (fun _ => v6_3_1_3) (by decide)
theorem v7_2_2_2 : Floor4 α 7 2 2 2 469 :=
  floor4_step 7 2 2 2 469 0 318 318 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_2_2) (fun _ => v7_2_1_2) (fun _ => v7_2_2_1) (fun _ => v6_3_2_2) (by decide)
theorem v7_2_3_1 : Floor4 α 7 2 3 1 465 :=
  floor4_step 7 2 3 1 465 0 314 318 318 362 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_3_1) (fun _ => v7_2_2_1) (fun _ => v7_2_3_0) (fun _ => v6_3_3_1) (by decide)
theorem v7_2_4_0 : Floor4 α 7 2 4 0 469 :=
  floor4_step 7 2 4 0 469 0 318 318 0 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_1_4_0) (fun _ => v7_2_3_0) (fun _ => floor_zero _) (fun _ => v6_3_4_0) (by decide)
theorem v7_3_0_3 : Floor4 α 7 3 0 3 469 :=
  floor4_step 7 3 0 3 469 0 318 0 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_0_3) (fun _ => floor_zero _) (fun _ => v7_3_0_2) (fun _ => v6_4_0_3) (by decide)
theorem v7_3_1_2 : Floor4 α 7 3 1 2 469 :=
  floor4_step 7 3 1 2 469 0 318 318 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_1_2) (fun _ => v7_3_0_2) (fun _ => v7_3_1_1) (fun _ => v6_4_1_2) (by decide)
theorem v7_3_2_1 : Floor4 α 7 3 2 1 469 :=
  floor4_step 7 3 2 1 469 0 318 318 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_2_1) (fun _ => v7_3_1_1) (fun _ => v7_3_2_0) (fun _ => v6_4_2_1) (by decide)
theorem v7_3_3_0 : Floor4 α 7 3 3 0 469 :=
  floor4_step 7 3 3 0 469 0 318 318 0 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_2_3_0) (fun _ => v7_3_2_0) (fun _ => floor_zero _) (fun _ => v6_4_3_0) (by decide)
theorem v7_4_0_2 : Floor4 α 7 4 0 2 469 :=
  floor4_step 7 4 0 2 469 0 318 0 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_0_2) (fun _ => floor_zero _) (fun _ => v7_4_0_1) (fun _ => v6_5_0_2) (by decide)
theorem v7_4_1_1 : Floor4 α 7 4 1 1 469 :=
  floor4_step 7 4 1 1 469 0 318 318 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_1_1) (fun _ => v7_4_0_1) (fun _ => v7_4_1_0) (fun _ => v6_5_1_1) (by decide)
theorem v7_4_2_0 : Floor4 α 7 4 2 0 469 :=
  floor4_step 7 4 2 0 469 0 318 318 0 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_3_2_0) (fun _ => v7_4_1_0) (fun _ => floor_zero _) (fun _ => v6_5_2_0) (by decide)
theorem v7_5_0_1 : Floor4 α 7 5 0 1 469 :=
  floor4_step 7 5 0 1 469 0 318 0 318 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_0_1) (fun _ => floor_zero _) (fun _ => v7_5_0_0) (fun _ => v6_6_0_1) (by decide)
theorem v7_5_1_0 : Floor4 α 7 5 1 0 469 :=
  floor4_step 7 5 1 0 469 0 318 318 0 366 (by decide)
    (fun _ => floor_zero _) (fun _ => v7_4_1_0) (fun _ => v7_5_0_0) (fun _ => floor_zero _) (fun _ => v6_6_1_0) (by decide)
theorem v8_0_0_4 : Floor4 α 8 0 0 4 412 :=
  floor4_step 8 0 0 4 412 0 0 0 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_3) (fun _ => v7_1_0_4) (by decide)
theorem v8_0_1_3 : Floor4 α 8 0 1 3 408 :=
  floor4_step 8 0 1 3 408 0 0 273 273 314 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_0_3) (fun _ => v8_0_1_2) (fun _ => v7_1_1_3) (by decide)
theorem v8_0_2_2 : Floor4 α 8 0 2 2 412 :=
  floor4_step 8 0 2 2 412 0 0 273 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_1_2) (fun _ => v8_0_2_1) (fun _ => v7_1_2_2) (by decide)
theorem v8_0_3_1 : Floor4 α 8 0 3 1 408 :=
  floor4_step 8 0 3 1 408 0 0 273 273 314 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_2_1) (fun _ => v8_0_3_0) (fun _ => v7_1_3_1) (by decide)
theorem v8_0_4_0 : Floor4 α 8 0 4 0 412 :=
  floor4_step 8 0 4 0 412 0 0 273 0 318 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_0_3_0) (fun _ => floor_zero _) (fun _ => v7_1_4_0) (by decide)
theorem v8_1_0_3 : Floor4 α 8 1 0 3 412 :=
  floor4_step 8 1 0 3 412 0 273 0 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_0_3) (fun _ => floor_zero _) (fun _ => v8_1_0_2) (fun _ => v7_2_0_3) (by decide)
theorem v8_1_1_2 : Floor4 α 8 1 1 2 412 :=
  floor4_step 8 1 1 2 412 0 273 273 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_1_2) (fun _ => v8_1_0_2) (fun _ => v8_1_1_1) (fun _ => v7_2_1_2) (by decide)
theorem v8_1_2_1 : Floor4 α 8 1 2 1 412 :=
  floor4_step 8 1 2 1 412 0 273 273 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_2_1) (fun _ => v8_1_1_1) (fun _ => v8_1_2_0) (fun _ => v7_2_2_1) (by decide)
theorem v8_1_3_0 : Floor4 α 8 1 3 0 412 :=
  floor4_step 8 1 3 0 412 0 273 273 0 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_0_3_0) (fun _ => v8_1_2_0) (fun _ => floor_zero _) (fun _ => v7_2_3_0) (by decide)
theorem v8_2_0_2 : Floor4 α 8 2 0 2 412 :=
  floor4_step 8 2 0 2 412 0 273 0 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_0_2) (fun _ => floor_zero _) (fun _ => v8_2_0_1) (fun _ => v7_3_0_2) (by decide)
theorem v8_2_1_1 : Floor4 α 8 2 1 1 412 :=
  floor4_step 8 2 1 1 412 0 273 273 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_1_1) (fun _ => v8_2_0_1) (fun _ => v8_2_1_0) (fun _ => v7_3_1_1) (by decide)
theorem v8_2_2_0 : Floor4 α 8 2 2 0 412 :=
  floor4_step 8 2 2 0 412 0 273 273 0 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_1_2_0) (fun _ => v8_2_1_0) (fun _ => floor_zero _) (fun _ => v7_3_2_0) (by decide)
theorem v8_3_0_1 : Floor4 α 8 3 0 1 412 :=
  floor4_step 8 3 0 1 412 0 273 0 273 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_0_1) (fun _ => floor_zero _) (fun _ => v8_3_0_0) (fun _ => v7_4_0_1) (by decide)
theorem v8_3_1_0 : Floor4 α 8 3 1 0 412 :=
  floor4_step 8 3 1 0 412 0 273 273 0 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_2_1_0) (fun _ => v8_3_0_0) (fun _ => floor_zero _) (fun _ => v7_4_1_0) (by decide)
theorem v8_4_0_0 : Floor4 α 8 4 0 0 412 :=
  floor4_step 8 4 0 0 412 0 273 0 0 318 (by decide)
    (fun _ => floor_zero _) (fun _ => v8_3_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v7_5_0_0) (by decide)
theorem v9_0_0_2 : Floor4 α 9 0 0 2 362 :=
  floor4_step 9 0 0 2 362 0 0 0 252 273 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_1) (fun _ => v8_1_0_2) (by decide)
theorem v9_0_1_1 : Floor4 α 9 0 1 1 362 :=
  floor4_step 9 0 1 1 362 0 0 252 252 273 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_0_1) (fun _ => v9_0_1_0) (fun _ => v8_1_1_1) (by decide)
theorem v9_0_2_0 : Floor4 α 9 0 2 0 362 :=
  floor4_step 9 0 2 0 362 0 0 252 0 273 (by decide)
    (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v9_0_1_0) (fun _ => floor_zero _) (fun _ => v8_1_2_0) (by decide)
theorem v9_1_0_1 : Floor4 α 9 1 0 1 362 :=
  floor4_step 9 1 0 1 362 0 252 0 252 273 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_0_1) (fun _ => floor_zero _) (fun _ => v9_1_0_0) (fun _ => v8_2_0_1) (by decide)
theorem v9_1_1_0 : Floor4 α 9 1 1 0 362 :=
  floor4_step 9 1 1 0 362 0 252 252 0 273 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_0_1_0) (fun _ => v9_1_0_0) (fun _ => floor_zero _) (fun _ => v8_2_1_0) (by decide)
theorem v9_2_0_0 : Floor4 α 9 2 0 0 362 :=
  floor4_step 9 2 0 0 362 0 252 0 0 273 (by decide)
    (fun _ => floor_zero _) (fun _ => v9_1_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => v8_3_0_0) (by decide)
theorem v10_0_0_0 : Floor4 α 10 0 0 0 388 :=
  floor4_step 10 0 0 0 388 194 0 0 0 0 (by decide)
    (fun _ => v9_0_0_0) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (fun _ => floor_zero _) (by decide)
end SharpHyperbola.Mixed
