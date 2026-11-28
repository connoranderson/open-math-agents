import RefProducts
import TailRows
import RefSphere0
import RefSphere1
import RefSphere2
import RefSphere3
import RefSphere4
import RefSphere5
import RefSphere6
import RefSphere7
import RefSphere8

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Refined
open Erdos142Nroot
def Bound (n : ℕ) : Prop := ∃ w, Pack n w ∧ (w+1)^1000≤n^1499

private theorem from_row {n k w a : ℕ} (row : Pack k w) (h : (w+1)^1000≤a^1499) (lo : a≤n) (hi : n≤k) : Bound n :=
  ⟨w,pack_shrink row hi,h.trans (Nat.pow_le_pow_left lo 1499)⟩

private theorem piece1 (n : ℕ) (ha : 351253712838657≤n) (hb : n≤2409308504186880) : Bound n := by
  exact from_row capv41afb44d0d (by decide : (6107848440795323125312+1)^1000≤351253712838657^1499) ha (by omega)

private theorem piece2 (n : ℕ) (ha : 26331743916033≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤351253712838656
  · exact from_row capve0751f8836 (by decide : (126133521131075554687+1)^1000≤26331743916033^1499) ha h
  · exact piece1 n (by omega) hb

private theorem piece3 (n : ℕ) (ha : 3049174018049≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26331743916032
  · exact from_row capv1b9868f528 (by decide : (4985998727179855612+1)^1000≤3049174018049^1499) ha h
  · exact piece2 n (by omega) hb

private theorem piece4 (n : ℕ) (ha : 525539295233≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3049174018048
  · exact from_row capv9b98ce05d8 (by decide : (346666176133506859+1)^1000≤525539295233^1499) ha h
  · exact piece3 n (by omega) hb

private theorem piece5 (n : ℕ) (ha : 119425036289≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤525539295232
  · exact from_row capv7eb80179c4 (by decide : (39517681959189760+1)^1000≤119425036289^1499) ha h
  · exact piece4 n (by omega) hb

private theorem piece6 (n : ℕ) (ha : 34835834881≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤119425036288
  · exact from_row capve12ac6c784 (by decide : (6177053052487358+1)^1000≤34835834881^1499) ha h
  · exact piece5 n (by omega) hb

private theorem piece7 (n : ℕ) (ha : 12233705473≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤34835834880
  · exact from_row capv473f99c60f (by decide : (1246785576215863+1)^1000≤12233705473^1499) ha h
  · exact piece6 n (by omega) hb

private theorem piece8 (n : ℕ) (ha : 5058395137≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12233705472
  · exact from_row capvbcb9c60bf9 (by decide : (325108055394071+1)^1000≤5058395137^1499) ha h
  · exact piece7 n (by omega) hb

private theorem piece9 (n : ℕ) (ha : 2341699585≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5058395136
  · exact from_row capvf77963ee42 (by decide : (102945566047324+1)^1000≤2341699585^1499) ha h
  · exact piece8 n (by omega) hb

private theorem piece10 (n : ℕ) (ha : 1255403521≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2341699584
  · exact from_row capv09e7186491 (by decide : (39336170443024+1)^1000≤1255403521^1499) ha h
  · exact piece9 n (by omega) hb

private theorem piece11 (n : ℕ) (ha : 731949057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1255403520
  · exact from_row capv4f659c8df4 (by decide : (17862732942187+1)^1000≤731949057^1499) ha h
  · exact piece10 n (by omega) hb

private theorem piece12 (n : ℕ) (ha : 447000577≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤731949056
  · exact from_row capv57680bc718 (by decide : (8789433398437+1)^1000≤447000577^1499) ha h
  · exact piece11 n (by omega) hb

private theorem piece13 (n : ℕ) (ha : 282006529≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤447000576
  · exact from_row capvcee4742d0a (by decide : (4324877929687+1)^1000≤282006529^1499) ha h
  · exact piece12 n (by omega) hb

private theorem piece14 (n : ℕ) (ha : 197345281≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤282006528
  · exact from_row capv56f18f7cd1 (by decide : (2420157733342+1)^1000≤197345281^1499) ha h
  · exact piece13 n (by omega) hb

private theorem piece15 (n : ℕ) (ha : 137035265≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤197345280
  · exact from_row Erdos142Nroot.seedRow41 (by decide : (1569214188360+1)^1000≤137035265^1499) ha h
  · exact piece14 n (by omega) hb

private theorem piece16 (n : ℕ) (ha : 103578625≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤137035264
  · exact from_row Erdos142Nroot.seedRow40 (by decide : (1025222549269+1)^1000≤103578625^1499) ha h
  · exact piece15 n (by omega) hb

private theorem piece17 (n : ℕ) (ha : 81773057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤103578624
  · exact from_row Erdos142Nroot.seedRow39 (by decide : (709322695312+1)^1000≤81773057^1499) ha h
  · exact piece16 n (by omega) hb

private theorem piece18 (n : ℕ) (ha : 70687745≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤81773056
  · exact from_row capv1b82568c1d (by decide : (507689081325+1)^1000≤70687745^1499) ha h
  · exact piece17 n (by omega) hb

private theorem piece19 (n : ℕ) (ha : 58752001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤70687744
  · exact from_row capvc13acd82f1 (by decide : (419395328051+1)^1000≤58752001^1499) ha h
  · exact piece18 n (by omega) hb

private theorem piece20 (n : ℕ) (ha : 46172161≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤58752000
  · exact from_row capv9f2d2b61e5 (by decide : (288325195312+1)^1000≤46172161^1499) ha h
  · exact piece19 n (by omega) hb

private theorem piece21 (n : ℕ) (ha : 36320257≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤46172160
  · exact from_row capv0decf829b9 (by decide : (211438476562+1)^1000≤36320257^1499) ha h
  · exact piece20 n (by omega) hb

private theorem piece22 (n : ℕ) (ha : 30052353≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤36320256
  · exact from_row capv257135177e (by decide : (161343848889+1)^1000≤30052353^1499) ha h
  · exact piece21 n (by omega) hb

private theorem piece23 (n : ℕ) (ha : 27611137≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤30052352
  · exact from_row capve15d5733b6 (by decide : (127376722807+1)^1000≤27611137^1499) ha h
  · exact piece22 n (by omega) hb

private theorem piece24 (n : ℕ) (ha : 24840705≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤27611136
  · exact from_row Erdos142Nroot.seedRow33 (by decide : (113706914062+1)^1000≤24840705^1499) ha h
  · exact piece23 n (by omega) hb

private theorem piece25 (n : ℕ) (ha : 23623681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤24840704
  · exact from_row capvfaba64515f (by decide : (100560570637+1)^1000≤23623681^1499) ha h
  · exact piece24 n (by omega) hb

private theorem piece26 (n : ℕ) (ha : 20594177≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23623680
  · exact from_row Erdos142Nroot.seedRow32 (by decide : (90780986103+1)^1000≤20594177^1499) ha h
  · exact piece25 n (by omega) hb

private theorem piece27 (n : ℕ) (ha : 18780161≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20594176
  · exact from_row Erdos142Nroot.seedRow31 (by decide : (79389924187+1)^1000≤18780161^1499) ha h
  · exact piece26 n (by omega) hb

private theorem piece28 (n : ℕ) (ha : 17927169≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18780160
  · exact from_row Erdos142Nroot.seedRow30 (by decide : (72358945312+1)^1000≤17927169^1499) ha h
  · exact piece27 n (by omega) hb

private theorem piece29 (n : ℕ) (ha : 17368065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17927168
  · exact from_row capv1705e98e58 (by decide : (70479492187+1)^1000≤17368065^1499) ha h
  · exact piece28 n (by omega) hb

private theorem piece30 (n : ℕ) (ha : 16998401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17368064
  · exact from_row Erdos142Nroot.seedRow29 (by decide : (62676255937+1)^1000≤16998401^1499) ha h
  · exact piece29 n (by omega) hb

private theorem piece31 (n : ℕ) (ha : 15777793≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16998400
  · exact from_row Erdos142Nroot.seedRow28 (by decide : (61149051562+1)^1000≤15777793^1499) ha h
  · exact piece30 n (by omega) hb

private theorem piece32 (n : ℕ) (ha : 15091332≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤15777792
  · exact from_row Erdos142Nroot.seedRow27 (by decide : (57665039062+1)^1000≤15091332^1499) ha h
  · exact piece31 n (by omega) hb

private theorem piece33 (n : ℕ) (ha : 14813697≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤15091331
  · exact from_row newv73842c5740 (by decide : (55976794538+1)^1000≤14813697^1499) ha h
  · exact piece32 n (by omega) hb

private theorem piece34 (n : ℕ) (ha : 14611969≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14813696
  · exact from_row capv122b8ba25a (by decide : (54319421812+1)^1000≤14611969^1499) ha h
  · exact piece33 n (by omega) hb

private theorem piece35 (n : ℕ) (ha : 14457857≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14611968
  · exact from_row Erdos142Nroot.seedRow22 (by decide : (53063226562+1)^1000≤14457857^1499) ha h
  · exact piece34 n (by omega) hb

private theorem piece36 (n : ℕ) (ha : 14057473≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14457856
  · exact from_row Erdos142Nroot.seedRow20 (by decide : (49481254687+1)^1000≤14057473^1499) ha h
  · exact piece35 n (by omega) hb

private theorem piece37 (n : ℕ) (ha : 13541377≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14057472
  · exact from_row capv59a4f00f4f (by decide : (48444505203+1)^1000≤13541377^1499) ha h
  · exact piece36 n (by omega) hb

private theorem piece38 (n : ℕ) (ha : 12829185≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13541376
  · exact from_row Erdos142Nroot.seedRow19 (by decide : (44842637812+1)^1000≤12829185^1499) ha h
  · exact piece37 n (by omega) hb

private theorem piece39 (n : ℕ) (ha : 12418561≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12829184
  · exact from_row capv762121a141 (by decide : (42883754062+1)^1000≤12418561^1499) ha h
  · exact piece38 n (by omega) hb

private theorem piece40 (n : ℕ) (ha : 11667585≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12418560
  · exact from_row Erdos142Nroot.seedRow17 (by decide : (39064148437+1)^1000≤11667585^1499) ha h
  · exact piece39 n (by omega) hb

private theorem piece41 (n : ℕ) (ha : 11546625≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11667584
  · exact from_row capva102339d78 (by decide : (38369674687+1)^1000≤11546625^1499) ha h
  · exact piece40 n (by omega) hb

private theorem piece42 (n : ℕ) (ha : 11200513≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11546624
  · exact from_row Erdos142Nroot.seedRow16 (by decide : (36762548091+1)^1000≤11200513^1499) ha h
  · exact piece41 n (by omega) hb

private theorem piece43 (n : ℕ) (ha : 11135361≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11200512
  · exact from_row Erdos142Nroot.seedRow15 (by decide : (36286253437+1)^1000≤11135361^1499) ha h
  · exact piece42 n (by omega) hb

private theorem piece44 (n : ℕ) (ha : 10779649≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11135360
  · exact from_row Erdos142Nroot.seedRow14 (by decide : (34403864062+1)^1000≤10779649^1499) ha h
  · exact piece43 n (by omega) hb

private theorem piece45 (n : ℕ) (ha : 10468865≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10779648
  · exact from_row Erdos142Nroot.seedRow13 (by decide : (32884601062+1)^1000≤10468865^1499) ha h
  · exact piece44 n (by omega) hb

private theorem piece46 (n : ℕ) (ha : 9940517≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10468864
  · exact from_row Erdos142Nroot.seedRow12 (by decide : (30840117187+1)^1000≤9940517^1499) ha h
  · exact piece45 n (by omega) hb

private theorem piece47 (n : ℕ) (ha : 9125889≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤9940516
  · exact from_row newv7d8370a3a9 (by decide : (26644396531+1)^1000≤9125889^1499) ha h
  · exact piece46 n (by omega) hb

private theorem piece48 (n : ℕ) (ha : 8512001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤9125888
  · exact from_row Erdos142Nroot.seedRow07 (by decide : (24347460937+1)^1000≤8512001^1499) ha h
  · exact piece47 n (by omega) hb

private theorem piece49 (n : ℕ) (ha : 8384001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8512000
  · exact from_row newv5ebb8ba93f (by decide : (23869499429+1)^1000≤8384001^1499) ha h
  · exact piece48 n (by omega) hb

private theorem piece50 (n : ℕ) (ha : 8354305≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8384000
  · exact from_row newv872724fd4c (by decide : (23536749429+1)^1000≤8354305^1499) ha h
  · exact piece49 n (by omega) hb

private theorem piece51 (n : ℕ) (ha : 8192001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8354304
  · exact from_row Erdos142Nroot.seedRow05 (by decide : (23048929687+1)^1000≤8192001^1499) ha h
  · exact piece50 n (by omega) hb

private theorem piece52 (n : ℕ) (ha : 8128001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8192000
  · exact from_row newva48fdf5b38 (by decide : (22704874429+1)^1000≤8128001^1499) ha h
  · exact piece51 n (by omega) hb

private theorem piece53 (n : ℕ) (ha : 8071937≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8128000
  · exact from_row newvb71a96d9d3 (by decide : (22351327554+1)^1000≤8071937^1499) ha h
  · exact piece52 n (by omega) hb

private theorem piece54 (n : ℕ) (ha : 8000001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8071936
  · exact from_row Erdos142Nroot.seedRow03 (by decide : (21101132812+1)^1000≤8000001^1499) ha h
  · exact piece53 n (by omega) hb

private theorem piece55 (n : ℕ) (ha : 7616001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8000000
  · exact from_row newv1f55810604 (by decide : (19876499429+1)^1000≤7616001^1499) ha h
  · exact piece54 n (by omega) hb

private theorem piece56 (n : ℕ) (ha : 7232001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7616000
  · exact from_row newv830d494652 (by decide : (19044624429+1)^1000≤7232001^1499) ha h
  · exact piece55 n (by omega) hb

private theorem piece57 (n : ℕ) (ha : 6912001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7232000
  · exact from_row newve62314e3c6 (by decide : (17859202554+1)^1000≤6912001^1499) ha h
  · exact piece56 n (by omega) hb

private theorem piece58 (n : ℕ) (ha : 6720001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6912000
  · exact from_row newv1945b4a883 (by decide : (16819358804+1)^1000≤6720001^1499) ha h
  · exact piece57 n (by omega) hb

private theorem piece59 (n : ℕ) (ha : 6528001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6720000
  · exact from_row Erdos142Nroot.rowv59ebe1d185 (by decide : (16382624429+1)^1000≤6528001^1499) ha h
  · exact piece58 n (by omega) hb

private theorem piece60 (n : ℕ) (ha : 6429697≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6528000
  · exact from_row newv945bb40708 (by decide : (15966686929+1)^1000≤6429697^1499) ha h
  · exact piece59 n (by omega) hb

private theorem piece61 (n : ℕ) (ha : 6324097≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6429696
  · exact from_row capv75b85739ba (by decide : (15326659991+1)^1000≤6324097^1499) ha h
  · exact piece60 n (by omega) hb

private theorem piece62 (n : ℕ) (ha : 6200001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6324096
  · exact from_row capvf590112aec (by decide : (15092813939+1)^1000≤6200001^1499) ha h
  · exact piece61 n (by omega) hb

private theorem piece63 (n : ℕ) (ha : 6121473≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6200000
  · exact from_row newvebb6f7a682 (by decide : (14599991929+1)^1000≤6121473^1499) ha h
  · exact piece62 n (by omega) hb

private theorem piece64 (n : ℕ) (ha : 5959681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6121472
  · exact from_row capv4dd219aae3 (by decide : (14095898437+1)^1000≤5959681^1499) ha h
  · exact piece63 n (by omega) hb

private theorem piece65 (n : ℕ) (ha : 5579521≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5959680
  · exact from_row capvfba08a9d75 (by decide : (12968712300+1)^1000≤5579521^1499) ha h
  · exact piece64 n (by omega) hb

private theorem piece66 (n : ℕ) (ha : 5529601≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5579520
  · exact from_row capv1fb4d20639 (by decide : (12539994538+1)^1000≤5529601^1499) ha h
  · exact piece65 n (by omega) hb

private theorem piece67 (n : ℕ) (ha : 5307393≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5529600
  · exact from_row Erdos142Nroot.rowv38b3fe95f5 (by decide : (11983195145+1)^1000≤5307393^1499) ha h
  · exact piece66 n (by omega) hb

private theorem piece68 (n : ℕ) (ha : 5120001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5307392
  · exact from_row weakv92aa3f45a1 (by decide : (11253841252+1)^1000≤5120001^1499) ha h
  · exact piece67 n (by omega) hb

private theorem piece69 (n : ℕ) (ha : 4736001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5120000
  · exact from_row Erdos142Nroot.rowv9592499ac8 (by decide : (9977186929+1)^1000≤4736001^1499) ha h
  · exact piece68 n (by omega) hb

private theorem piece70 (n : ℕ) (ha : 4480001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4736000
  · exact from_row Erdos142Nroot.rowvde11a3bb4a (by decide : (9228499429+1)^1000≤4480001^1499) ha h
  · exact piece69 n (by omega) hb

private theorem piece71 (n : ℕ) (ha : 4224001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4480000
  · exact from_row newvc7a56c8ad3 (by decide : (8500608804+1)^1000≤4224001^1499) ha h
  · exact piece70 n (by omega) hb

private theorem piece72 (n : ℕ) (ha : 4096001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4224000
  · exact from_row newvfdf576d7a1 (by decide : (8126265054+1)^1000≤4096001^1499) ha h
  · exact piece71 n (by omega) hb

private theorem piece73 (n : ℕ) (ha : 3904001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4096000
  · exact from_row newv39f77a29fd (by decide : (7585546304+1)^1000≤3904001^1499) ha h
  · exact piece72 n (by omega) hb

private theorem piece74 (n : ℕ) (ha : 3712001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3904000
  · exact from_row newva5f3406fc4 (by decide : (6899249429+1)^1000≤3712001^1499) ha h
  · exact piece73 n (by omega) hb

private theorem piece75 (n : ℕ) (ha : 3584001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3712000
  · exact from_row newvc671553a84 (by decide : (6670483804+1)^1000≤3584001^1499) ha h
  · exact piece74 n (by omega) hb

private theorem piece76 (n : ℕ) (ha : 3520001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3584000
  · exact from_row Erdos142Nroot.rowvbbec8a0df1 (by decide : (6212952554+1)^1000≤3520001^1499) ha h
  · exact piece75 n (by omega) hb

private theorem piece77 (n : ℕ) (ha : 3392001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3520000
  · exact from_row newv87c9dcf755 (by decide : (6129765054+1)^1000≤3392001^1499) ha h
  · exact piece76 n (by omega) hb

private theorem piece78 (n : ℕ) (ha : 3264001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3392000
  · exact from_row Erdos142Nroot.rowv961b580da2 (by decide : (5651436929+1)^1000≤3264001^1499) ha h
  · exact piece77 n (by omega) hb

private theorem piece79 (n : ℕ) (ha : 3136001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3264000
  · exact from_row Erdos142Nroot.rowv5239b45faa (by decide : (5464265054+1)^1000≤3136001^1499) ha h
  · exact piece78 n (by omega) hb

private theorem piece80 (n : ℕ) (ha : 3072001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3136000
  · exact from_row Erdos142Nroot.rowv12bd6ad49b (by decide : (5277093179+1)^1000≤3072001^1499) ha h
  · exact piece79 n (by omega) hb

private theorem piece81 (n : ℕ) (ha : 3008001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3072000
  · exact from_row newvddc5bd0511 (by decide : (5089921304+1)^1000≤3008001^1499) ha h
  · exact piece80 n (by omega) hb

private theorem piece82 (n : ℕ) (ha : 2947585≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3008000
  · exact from_row Erdos142Nroot.rowv6df0cad2ba (by decide : (4965140054+1)^1000≤2947585^1499) ha h
  · exact piece81 n (by omega) hb

private theorem piece83 (n : ℕ) (ha : 2816001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2947584
  · exact from_row weakvfe69685aac (by decide : (4608715941+1)^1000≤2816001^1499) ha h
  · exact piece82 n (by omega) hb

private theorem piece84 (n : ℕ) (ha : 2764801≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2816000
  · exact from_row Erdos142Nroot.rowv6c75a9dfcb (by decide : (4466015054+1)^1000≤2764801^1499) ha h
  · exact piece83 n (by omega) hb

private theorem piece85 (n : ℕ) (ha : 2626561≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2764800
  · exact from_row Erdos142Nroot.rowvda3b28b7c2 (by decide : (4042343270+1)^1000≤2626561^1499) ha h
  · exact piece84 n (by omega) hb

private theorem piece86 (n : ℕ) (ha : 2560001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2626560
  · exact from_row newvaa5806ba89 (by decide : (4002772695+1)^1000≤2560001^1499) ha h
  · exact piece85 n (by omega) hb

private theorem piece87 (n : ℕ) (ha : 2432001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2560000
  · exact from_row Erdos142Nroot.rowva107f36700 (by decide : (3613343179+1)^1000≤2432001^1499) ha h
  · exact piece86 n (by omega) hb

private theorem piece88 (n : ℕ) (ha : 2304001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2432000
  · exact from_row Erdos142Nroot.rowvba8857dc64 (by decide : (3426171304+1)^1000≤2304001^1499) ha h
  · exact piece87 n (by omega) hb

private theorem piece89 (n : ℕ) (ha : 2240001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2304000
  · exact from_row Erdos142Nroot.rowvc2d31dfb68 (by decide : (3259796304+1)^1000≤2240001^1499) ha h
  · exact piece88 n (by omega) hb

private theorem piece90 (n : ℕ) (ha : 2176001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2240000
  · exact from_row Erdos142Nroot.rowv312e05bf64 (by decide : (3114218179+1)^1000≤2176001^1499) ha h
  · exact piece89 n (by omega) hb

private theorem piece91 (n : ℕ) (ha : 2112001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2176000
  · exact from_row Erdos142Nroot.rowv1b10c0ec14 (by decide : (3010233804+1)^1000≤2112001^1499) ha h
  · exact piece90 n (by omega) hb

private theorem piece92 (n : ℕ) (ha : 2048001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2112000
  · exact from_row Erdos142Nroot.rowv793e95379a (by decide : (2843858804+1)^1000≤2048001^1499) ha h
  · exact piece91 n (by omega) hb

private theorem piece93 (n : ℕ) (ha : 1920001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2048000
  · exact from_row Erdos142Nroot.rowv4e09b08fb2 (by decide : (2531905679+1)^1000≤1920001^1499) ha h
  · exact piece92 n (by omega) hb

private theorem piece94 (n : ℕ) (ha : 1856001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1920000
  · exact from_row Erdos142Nroot.rowva6c7b2f3a2 (by decide : (2365530679+1)^1000≤1856001^1499) ha h
  · exact piece93 n (by omega) hb

private theorem piece95 (n : ℕ) (ha : 1792001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1856000
  · exact from_row newve4caea2eaa (by decide : (2303140054+1)^1000≤1792001^1499) ha h
  · exact piece94 n (by omega) hb

private theorem piece96 (n : ℕ) (ha : 1728001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1792000
  · exact from_row Erdos142Nroot.rowvc572fb6ee2 (by decide : (2157561929+1)^1000≤1728001^1499) ha h
  · exact piece95 n (by omega) hb

private theorem piece97 (n : ℕ) (ha : 1664001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1728000
  · exact from_row Erdos142Nroot.rowv17190adc99 (by decide : (2074374429+1)^1000≤1664001^1499) ha h
  · exact piece96 n (by omega) hb

private theorem piece98 (n : ℕ) (ha : 1587201≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1664000
  · exact from_row Erdos142Nroot.rowv343677eeae (by decide : (1970390054+1)^1000≤1587201^1499) ha h
  · exact piece97 n (by omega) hb

private theorem piece99 (n : ℕ) (ha : 1536001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1587200
  · exact from_row Erdos142Nroot.rowv4f0b75e9d5 (by decide : (1859599429+1)^1000≤1536001^1499) ha h
  · exact piece98 n (by omega) hb

private theorem piece100 (n : ℕ) (ha : 1472001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1536000
  · exact from_row Erdos142Nroot.rowvc1cda936ed (by decide : (1741624429+1)^1000≤1472001^1499) ha h
  · exact piece99 n (by omega) hb

private theorem piece101 (n : ℕ) (ha : 1438401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1472000
  · exact from_row Erdos142Nroot.rowv32c4db8183 (by decide : (1700030679+1)^1000≤1438401^1499) ha h
  · exact piece100 n (by omega) hb

private theorem piece102 (n : ℕ) (ha : 1433601≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1438400
  · exact from_row newvc721f3ce3f (by decide : (1691560679+1)^1000≤1433601^1499) ha h
  · exact piece101 n (by omega) hb

private theorem piece103 (n : ℕ) (ha : 1424164≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1433600
  · exact from_row Erdos142Nroot.rowva2a88fd739 (by decide : (1675661213+1)^1000≤1424164^1499) ha h
  · exact piece102 n (by omega) hb

private theorem piece104 (n : ℕ) (ha : 1419209≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1424163
  · exact from_row newv4a45cd6dae (by decide : (1666929278+1)^1000≤1419209^1499) ha h
  · exact piece103 n (by omega) hb

private theorem piece105 (n : ℕ) (ha : 1418563≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1419208
  · exact from_row newv09ca638f47 (by decide : (1665791895+1)^1000≤1418563^1499) ha h
  · exact piece104 n (by omega) hb

private theorem piece106 (n : ℕ) (ha : 1418495≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1418562
  · exact from_row newv3d11cf898e (by decide : (1665672801+1)^1000≤1418495^1499) ha h
  · exact piece105 n (by omega) hb

private theorem piece107 (n : ℕ) (ha : 1418492≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1418494
  · exact from_row newv9721742437 (by decide : (1665668177+1)^1000≤1418492^1499) ha h
  · exact piece106 n (by omega) hb

private theorem piece108 (n : ℕ) (ha : 1416193≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1418491
  · exact from_row newvf1e967139b (by decide : (1649106288+1)^1000≤1416193^1499) ha h
  · exact piece107 n (by omega) hb

private theorem piece109 (n : ℕ) (ha : 1408001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1416192
  · exact from_row weakv3a7bce2eda (by decide : (1607691607+1)^1000≤1408001^1499) ha h
  · exact piece108 n (by omega) hb

private theorem piece110 (n : ℕ) (ha : 1382401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1408000
  · exact from_row Erdos142Nroot.rowvd682ba58b9 (by decide : (1533655679+1)^1000≤1382401^1499) ha h
  · exact piece109 n (by omega) hb

private theorem piece111 (n : ℕ) (ha : 1296001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1382400
  · exact from_row newv3169df3fb0 (by decide : (1395392645+1)^1000≤1296001^1499) ha h
  · exact piece110 n (by omega) hb

private theorem piece112 (n : ℕ) (ha : 1216001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1296000
  · exact from_row newv9fc1954254 (by decide : (1319459920+1)^1000≤1216001^1499) ha h
  · exact piece111 n (by omega) hb

private theorem piece113 (n : ℕ) (ha : 1152001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1216000
  · exact from_row newv06e925660d (by decide : (1200905679+1)^1000≤1152001^1499) ha h
  · exact piece112 n (by omega) hb

private theorem piece114 (n : ℕ) (ha : 1088001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1152000
  · exact from_row newv2483e952a2 (by decide : (1117718179+1)^1000≤1088001^1499) ha h
  · exact piece113 n (by omega) hb

private theorem piece115 (n : ℕ) (ha : 1062721≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1088000
  · exact from_row newvd187ae9d4b (by decide : (1055327554+1)^1000≤1062721^1499) ha h
  · exact piece114 n (by omega) hb

private theorem piece116 (n : ℕ) (ha : 1014192≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1062720
  · exact from_row newv66379a8558 (by decide : (1002895320+1)^1000≤1014192^1499) ha h
  · exact piece115 n (by omega) hb

private theorem piece117 (n : ℕ) (ha : 901739≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1014191
  · exact from_row Erdos142Nroot.rowv14deef2def (by decide : (844629090+1)^1000≤901739^1499) ha h
  · exact piece116 n (by omega) hb

private theorem piece118 (n : ℕ) (ha : 893534≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤901738
  · exact from_row newvbb0c8a92fd (by decide : (811410132+1)^1000≤893534^1499) ha h
  · exact piece117 n (by omega) hb

private theorem piece119 (n : ℕ) (ha : 827797≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤893533
  · exact from_row Erdos142Nroot.rowvb32a076a8b (by decide : (742963422+1)^1000≤827797^1499) ha h
  · exact piece118 n (by omega) hb

private theorem piece120 (n : ℕ) (ha : 820311≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤827796
  · exact from_row newv0c66d304d4 (by decide : (659389131+1)^1000≤820311^1499) ha h
  · exact piece119 n (by omega) hb

private theorem piece121 (n : ℕ) (ha : 762713≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤820310
  · exact from_row Erdos142Nroot.rowv69f022ad4a (by decide : (657141508+1)^1000≤762713^1499) ha h
  · exact piece120 n (by omega) hb

private theorem piece122 (n : ℕ) (ha : 755857≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤762712
  · exact from_row newvf1d8279a77 (by decide : (613052147+1)^1000≤755857^1499) ha h
  · exact piece121 n (by omega) hb

private theorem piece123 (n : ℕ) (ha : 726552≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤755856
  · exact from_row Erdos142Nroot.rowv6c30f50162 (by decide : (610995610+1)^1000≤726552^1499) ha h
  · exact piece122 n (by omega) hb

private theorem piece124 (n : ℕ) (ha : 720044≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤726551
  · exact from_row newve423ef0ba8 (by decide : (560382765+1)^1000≤720044^1499) ha h
  · exact piece123 n (by omega) hb

private theorem piece125 (n : ℕ) (ha : 684343≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤720043
  · exact from_row Erdos142Nroot.rowv3f4fb5f27f (by decide : (558566528+1)^1000≤684343^1499) ha h
  · exact piece124 n (by omega) hb

private theorem piece126 (n : ℕ) (ha : 678240≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤684342
  · exact from_row newvb3c3dd0452 (by decide : (512395734+1)^1000≤678240^1499) ha h
  · exact piece125 n (by omega) hb

private theorem piece127 (n : ℕ) (ha : 641761≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤678239
  · exact from_row Erdos142Nroot.rowv33c2108ec1 (by decide : (507284776+1)^1000≤641761^1499) ha h
  · exact piece126 n (by omega) hb

private theorem piece128 (n : ℕ) (ha : 636065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤641760
  · exact from_row newvb2d369b7d8 (by decide : (484001579+1)^1000≤636065^1499) ha h
  · exact piece127 n (by omega) hb

private theorem piece129 (n : ℕ) (ha : 613556≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤636064
  · exact from_row Erdos142Nroot.rowv550e41f6e2 (by decide : (474234652+1)^1000≤613556^1499) ha h
  · exact piece128 n (by omega) hb

private theorem piece130 (n : ℕ) (ha : 608129≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤613555
  · exact from_row newv50f325e824 (by decide : (451319453+1)^1000≤608129^1499) ha h
  · exact piece129 n (by omega) hb

private theorem piece131 (n : ℕ) (ha : 587235≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤608128
  · exact from_row Erdos142Nroot.rowv51aec49f2a (by decide : (444066596+1)^1000≤587235^1499) ha h
  · exact piece130 n (by omega) hb

private theorem piece132 (n : ℕ) (ha : 582057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤587234
  · exact from_row newv3775e365ff (by decide : (412577394+1)^1000≤582057^1499) ha h
  · exact piece131 n (by omega) hb

private theorem piece133 (n : ℕ) (ha : 557267≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤582056
  · exact from_row Erdos142Nroot.rowv1de5ab5689 (by decide : (410532985+1)^1000≤557267^1499) ha h
  · exact piece132 n (by omega) hb

private theorem piece134 (n : ℕ) (ha : 552373≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤557266
  · exact from_row newv84c18fcd0b (by decide : (401288912+1)^1000≤552373^1499) ha h
  · exact piece133 n (by omega) hb

private theorem piece135 (n : ℕ) (ha : 538555≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤552372
  · exact from_row Erdos142Nroot.rowvfb6ce51719 (by decide : (390044047+1)^1000≤538555^1499) ha h
  · exact piece134 n (by omega) hb

private theorem piece136 (n : ℕ) (ha : 533838≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤538554
  · exact from_row newvef6bded90b (by decide : (373449771+1)^1000≤533838^1499) ha h
  · exact piece135 n (by omega) hb

private theorem piece137 (n : ℕ) (ha : 511103≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤533837
  · exact from_row Erdos142Nroot.rowva89684eb8e (by decide : (360622741+1)^1000≤511103^1499) ha h
  · exact piece136 n (by omega) hb

private theorem piece138 (n : ℕ) (ha : 506644≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤511102
  · exact from_row newv627ad4f6c6 (by decide : (285809523+1)^1000≤506644^1499) ha h
  · exact piece137 n (by omega) hb

private theorem piece139 (n : ℕ) (ha : 436289≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤506643
  · exact from_row Erdos142Nroot.rowvf318328812 (by decide : (284459453+1)^1000≤436289^1499) ha h
  · exact piece138 n (by omega) hb

private theorem piece140 (n : ℕ) (ha : 432528≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤436288
  · exact from_row newv9669357ebb (by decide : (262000770+1)^1000≤432528^1499) ha h
  · exact piece139 n (by omega) hb

private theorem piece141 (n : ℕ) (ha : 411063≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤432527
  · exact from_row Erdos142Nroot.rowv0196279168 (by decide : (260164318+1)^1000≤411063^1499) ha h
  · exact piece140 n (by omega) hb

private theorem piece142 (n : ℕ) (ha : 407536≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤411062
  · exact from_row newvf762cff35d (by decide : (252789998+1)^1000≤407536^1499) ha h
  · exact piece141 n (by omega) hb

private theorem piece143 (n : ℕ) (ha : 389437≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤407535
  · exact from_row Erdos142Nroot.rowv15e6162d34 (by decide : (239918853+1)^1000≤389437^1499) ha h
  · exact piece142 n (by omega) hb

private theorem piece144 (n : ℕ) (ha : 386109≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤389436
  · exact from_row newva1b50d145c (by decide : (206699806+1)^1000≤386109^1499) ha h
  · exact piece143 n (by omega) hb

private theorem piece145 (n : ℕ) (ha : 351630≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤386108
  · exact from_row Erdos142Nroot.rowv4d6d9d1e1b (by decide : (205864305+1)^1000≤351630^1499) ha h
  · exact piece144 n (by omega) hb

private theorem piece146 (n : ℕ) (ha : 348649≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤351629
  · exact from_row newv0c7ccdd5d8 (by decide : (185698007+1)^1000≤348649^1499) ha h
  · exact piece145 n (by omega) hb

private theorem piece147 (n : ℕ) (ha : 327203≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤348648
  · exact from_row Erdos142Nroot.rowve117300436 (by decide : (184803045+1)^1000≤327203^1499) ha h
  · exact piece146 n (by omega) hb

private theorem piece148 (n : ℕ) (ha : 324444≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤327202
  · exact from_row newv8f97a9c0ec (by decide : (174947301+1)^1000≤324444^1499) ha h
  · exact piece147 n (by omega) hb

private theorem piece149 (n : ℕ) (ha : 314106≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤324443
  · exact from_row Erdos142Nroot.rowv48d20af105 (by decide : (173826678+1)^1000≤314106^1499) ha h
  · exact piece148 n (by omega) hb

private theorem piece150 (n : ℕ) (ha : 311467≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤314105
  · exact from_row newv4694942a7b (by decide : (169337417+1)^1000≤311467^1499) ha h
  · exact piece149 n (by omega) hb

private theorem piece151 (n : ℕ) (ha : 305806≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤311466
  · exact from_row Erdos142Nroot.rowvd03080c416 (by decide : (166986718+1)^1000≤305806^1499) ha h
  · exact piece150 n (by omega) hb

private theorem piece152 (n : ℕ) (ha : 303242≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤305805
  · exact from_row newv82312d07d0 (by decide : (153007261+1)^1000≤303242^1499) ha h
  · exact piece151 n (by omega) hb

private theorem piece153 (n : ℕ) (ha : 287846≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤303241
  · exact from_row Erdos142Nroot.rowvc94bf48ce2 (by decide : (152503175+1)^1000≤287846^1499) ha h
  · exact piece152 n (by omega) hb

private theorem piece154 (n : ℕ) (ha : 285443≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤287845
  · exact from_row newv997b25782a (by decide : (140335536+1)^1000≤285443^1499) ha h
  · exact piece153 n (by omega) hb

private theorem piece155 (n : ℕ) (ha : 271491≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤285442
  · exact from_row Erdos142Nroot.rowv0bae77d6e9 (by decide : (139700551+1)^1000≤271491^1499) ha h
  · exact piece154 n (by omega) hb

private theorem piece156 (n : ℕ) (ha : 269236≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤271490
  · exact from_row newv044c94ab2b (by decide : (129709050+1)^1000≤269236^1499) ha h
  · exact piece155 n (by omega) hb

private theorem piece157 (n : ℕ) (ha : 258071≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤269235
  · exact from_row Erdos142Nroot.rowv0622220057 (by decide : (129477849+1)^1000≤258071^1499) ha h
  · exact piece156 n (by omega) hb

private theorem piece158 (n : ℕ) (ha : 255936≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤258070
  · exact from_row newv18a71fc1e2 (by decide : (121011958+1)^1000≤255936^1499) ha h
  · exact piece157 n (by omega) hb

private theorem piece159 (n : ℕ) (ha : 215284≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤255935
  · exact from_row Erdos142Nroot.rowva5a9fa6329 (by decide : (98669778+1)^1000≤215284^1499) ha h
  · exact piece158 n (by omega) hb

private theorem piece160 (n : ℕ) (ha : 213529≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤215283
  · exact from_row newvc9e0765503 (by decide : (87223128+1)^1000≤213529^1499) ha h
  · exact piece159 n (by omega) hb

private theorem piece161 (n : ℕ) (ha : 198163≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤213528
  · exact from_row Erdos142Nroot.rowvdfde050593 (by decide : (87143395+1)^1000≤198163^1499) ha h
  · exact piece160 n (by omega) hb

private theorem piece162 (n : ℕ) (ha : 196558≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤198162
  · exact from_row newva9dd0ec661 (by decide : (71590201+1)^1000≤196558^1499) ha h
  · exact piece161 n (by omega) hb

private theorem piece163 (n : ℕ) (ha : 172697≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤196557
  · exact from_row Erdos142Nroot.rowvf906c40bf1 (by decide : (70907011+1)^1000≤172697^1499) ha h
  · exact piece162 n (by omega) hb

private theorem piece164 (n : ℕ) (ha : 171314≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤172696
  · exact from_row newv7cac2432b1 (by decide : (61158410+1)^1000≤171314^1499) ha h
  · exact piece163 n (by omega) hb

private theorem piece165 (n : ℕ) (ha : 156382≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤171313
  · exact from_row Erdos142Nroot.rowv9d5f4bf4e2 (by decide : (61105989+1)^1000≤156382^1499) ha h
  · exact piece164 n (by omega) hb

private theorem piece166 (n : ℕ) (ha : 155140≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤156381
  · exact from_row newv421c05be71 (by decide : (56074797+1)^1000≤155140^1499) ha h
  · exact piece165 n (by omega) hb

private theorem piece167 (n : ℕ) (ha : 146904≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤155139
  · exact from_row Erdos142Nroot.rowvef0b18249b (by decide : (55639185+1)^1000≤146904^1499) ha h
  · exact piece166 n (by omega) hb

private theorem piece168 (n : ℕ) (ha : 145743≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤146903
  · exact from_row newv8f7858081c (by decide : (50638325+1)^1000≤145743^1499) ha h
  · exact piece167 n (by omega) hb

private theorem piece169 (n : ℕ) (ha : 137427≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤145742
  · exact from_row Erdos142Nroot.rowv9742219369 (by decide : (50346273+1)^1000≤137427^1499) ha h
  · exact piece168 n (by omega) hb

private theorem piece170 (n : ℕ) (ha : 136347≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤137426
  · exact from_row newv5d0efd9226 (by decide : (43502859+1)^1000≤136347^1499) ha h
  · exact piece169 n (by omega) hb

private theorem piece171 (n : ℕ) (ha : 124375≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤136346
  · exact from_row Erdos142Nroot.rowv7a80f99966 (by decide : (43351188+1)^1000≤124375^1499) ha h
  · exact piece170 n (by omega) hb

private theorem piece172 (n : ℕ) (ha : 123406≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤124374
  · exact from_row newv9f51d5c9bd (by decide : (35504752+1)^1000≤123406^1499) ha h
  · exact piece171 n (by omega) hb

private theorem piece173 (n : ℕ) (ha : 108796≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤123405
  · exact from_row Erdos142Nroot.rowvaf5f00e3f0 (by decide : (35471436+1)^1000≤108796^1499) ha h
  · exact piece172 n (by omega) hb

private theorem piece174 (n : ℕ) (ha : 107958≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤108795
  · exact from_row newv0e3b2b8244 (by decide : (30498376+1)^1000≤107958^1499) ha h
  · exact piece173 n (by omega) hb

private theorem piece175 (n : ℕ) (ha : 98102≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤107957
  · exact from_row Erdos142Nroot.rowvce81527f7d (by decide : (30375311+1)^1000≤98102^1499) ha h
  · exact piece174 n (by omega) hb

private theorem piece176 (n : ℕ) (ha : 97353≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤98101
  · exact from_row newv375d28d48a (by decide : (25725522+1)^1000≤97353^1499) ha h
  · exact piece175 n (by omega) hb

private theorem piece177 (n : ℕ) (ha : 86329≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤97352
  · exact from_row Erdos142Nroot.rowvf455b03fce (by decide : (25078222+1)^1000≤86329^1499) ha h
  · exact piece176 n (by omega) hb

private theorem piece178 (n : ℕ) (ha : 85678≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤86328
  · exact from_row newv5673aea5bb (by decide : (21607870+1)^1000≤85678^1499) ha h
  · exact piece177 n (by omega) hb

private theorem piece179 (n : ℕ) (ha : 78097≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤85677
  · exact from_row Erdos142Nroot.rowva3fcaa830d (by decide : (21580261+1)^1000≤78097^1499) ha h
  · exact piece178 n (by omega) hb

private theorem piece180 (n : ℕ) (ha : 77513≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤78096
  · exact from_row newvdebede3b82 (by decide : (19178285+1)^1000≤77513^1499) ha h
  · exact piece179 n (by omega) hb

private theorem piece181 (n : ℕ) (ha : 72129≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤77512
  · exact from_row Erdos142Nroot.rowv8075caf8ce (by decide : (19155822+1)^1000≤72129^1499) ha h
  · exact piece180 n (by omega) hb

private theorem piece182 (n : ℕ) (ha : 71593≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤72128
  · exact from_row newv73fbe2eb8d (by decide : (17546395+1)^1000≤71593^1499) ha h
  · exact piece181 n (by omega) hb

private theorem piece183 (n : ℕ) (ha : 66941≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤71592
  · exact from_row Erdos142Nroot.rowvc5faee36e5 (by decide : (17127972+1)^1000≤66941^1499) ha h
  · exact piece182 n (by omega) hb

private theorem piece184 (n : ℕ) (ha : 66447≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤66940
  · exact from_row newv38cab41c53 (by decide : (14423635+1)^1000≤66447^1499) ha h
  · exact piece183 n (by omega) hb

private theorem piece185 (n : ℕ) (ha : 59654≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤66446
  · exact from_row Erdos142Nroot.rowv4ef717ee2b (by decide : (14410621+1)^1000≤59654^1499) ha h
  · exact piece184 n (by omega) hb

private theorem piece186 (n : ℕ) (ha : 59219≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59653
  · exact from_row newv1d7186c9aa (by decide : (12414372+1)^1000≤59219^1499) ha h
  · exact piece185 n (by omega) hb

private theorem piece187 (n : ℕ) (ha : 53972≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59218
  · exact from_row Erdos142Nroot.rowv8a77256c7f (by decide : (12402582+1)^1000≤53972^1499) ha h
  · exact piece186 n (by omega) hb

private theorem piece188 (n : ℕ) (ha : 53581≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤53971
  · exact from_row newv1894fd6b41 (by decide : (10787145+1)^1000≤53581^1499) ha h
  · exact piece187 n (by omega) hb

private theorem piece189 (n : ℕ) (ha : 49059≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤53580
  · exact from_row Erdos142Nroot.rowvb0ed21604d (by decide : (10749253+1)^1000≤49059^1499) ha h
  · exact piece188 n (by omega) hb

private theorem piece190 (n : ℕ) (ha : 48707≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤49058
  · exact from_row newvba17435f2a (by decide : (9108907+1)^1000≤48707^1499) ha h
  · exact piece189 n (by omega) hb

private theorem piece191 (n : ℕ) (ha : 43892≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤48706
  · exact from_row Erdos142Nroot.rowvc0a15e0a60 (by decide : (9097668+1)^1000≤43892^1499) ha h
  · exact piece190 n (by omega) hb

private theorem piece192 (n : ℕ) (ha : 43580≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤43891
  · exact from_row newv4fb38c1d40 (by decide : (7811963+1)^1000≤43580^1499) ha h
  · exact piece191 n (by omega) hb

private theorem piece193 (n : ℕ) (ha : 39607≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤43579
  · exact from_row Erdos142Nroot.rowv5c6362f5fb (by decide : (7799360+1)^1000≤39607^1499) ha h
  · exact piece192 n (by omega) hb

private theorem piece194 (n : ℕ) (ha : 39329≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤39606
  · exact from_row newv9c42026446 (by decide : (6746312+1)^1000≤39329^1499) ha h
  · exact piece193 n (by omega) hb

private theorem piece195 (n : ℕ) (ha : 35924≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤39328
  · exact from_row Erdos142Nroot.rowve635133111 (by decide : (6737795+1)^1000≤35924^1499) ha h
  · exact piece194 n (by omega) hb

private theorem piece196 (n : ℕ) (ha : 35674≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤35923
  · exact from_row newv1d859cb1f0 (by decide : (6075028+1)^1000≤35674^1499) ha h
  · exact piece195 n (by omega) hb

private theorem piece197 (n : ℕ) (ha : 33480≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤35673
  · exact from_row Erdos142Nroot.rowv9f84145928 (by decide : (6062264+1)^1000≤33480^1499) ha h
  · exact piece196 n (by omega) hb

private theorem piece198 (n : ℕ) (ha : 33248≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤33479
  · exact from_row newv7febcadb52 (by decide : (4973758+1)^1000≤33248^1499) ha h
  · exact piece197 n (by omega) hb

private theorem piece199 (n : ℕ) (ha : 29184≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤33247
  · exact from_row Erdos142Nroot.rowv868702953a (by decide : (4934520+1)^1000≤29184^1499) ha h
  · exact piece198 n (by omega) hb

private theorem piece200 (n : ℕ) (ha : 28985≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤29183
  · exact from_row newv882ed10bec (by decide : (4320625+1)^1000≤28985^1499) ha h
  · exact piece199 n (by omega) hb

private theorem piece201 (n : ℕ) (ha : 26681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤28984
  · exact from_row Erdos142Nroot.rowv579a276fc4 (by decide : (4313757+1)^1000≤26681^1499) ha h
  · exact piece200 n (by omega) hb

private theorem piece202 (n : ℕ) (ha : 26500≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26680
  · exact from_row newvfe2ba35930 (by decide : (3680556+1)^1000≤26500^1499) ha h
  · exact piece201 n (by omega) hb

private theorem piece203 (n : ℕ) (ha : 23849≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26499
  · exact from_row Erdos142Nroot.rowv8e51a1eebe (by decide : (3646038+1)^1000≤23849^1499) ha h
  · exact piece202 n (by omega) hb

private theorem piece204 (n : ℕ) (ha : 23690≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23848
  · exact from_row newv1ac05f2508 (by decide : (3000545+1)^1000≤23690^1499) ha h
  · exact piece203 n (by omega) hb

private theorem piece205 (n : ℕ) (ha : 20914≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23689
  · exact from_row Erdos142Nroot.rowv037a5a96aa (by decide : (2994505+1)^1000≤20914^1499) ha h
  · exact piece204 n (by omega) hb

private theorem piece206 (n : ℕ) (ha : 20776≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20913
  · exact from_row newv8656be4377 (by decide : (2647864+1)^1000≤20776^1499) ha h
  · exact piece205 n (by omega) hb

private theorem piece207 (n : ℕ) (ha : 18046≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20775
  · exact from_row Erdos142Nroot.rowv6baa8c8571 (by decide : (2400528+1)^1000≤18046^1499) ha h
  · exact piece206 n (by omega) hb

private theorem piece208 (n : ℕ) (ha : 17929≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18045
  · exact from_row newvd7a33c7675 (by decide : (2032811+1)^1000≤17929^1499) ha h
  · exact piece207 n (by omega) hb

private theorem piece209 (n : ℕ) (ha : 16133≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17928
  · exact from_row Erdos142Nroot.rowv2803bdcf6f (by decide : (2029245+1)^1000≤16133^1499) ha h
  · exact piece208 n (by omega) hb

private theorem piece210 (n : ℕ) (ha : 16029≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16132
  · exact from_row newvecd9a39750 (by decide : (1763785+1)^1000≤16029^1499) ha h
  · exact piece209 n (by omega) hb

private theorem piece211 (n : ℕ) (ha : 14658≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16028
  · exact from_row Erdos142Nroot.rowvfc476f9702 (by decide : (1757655+1)^1000≤14658^1499) ha h
  · exact piece210 n (by omega) hb

private theorem piece212 (n : ℕ) (ha : 14565≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14657
  · exact from_row newv49907e312b (by decide : (1498450+1)^1000≤14565^1499) ha h
  · exact piece211 n (by omega) hb

private theorem piece213 (n : ℕ) (ha : 13148≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14564
  · exact from_row Erdos142Nroot.rowva49eaf90c9 (by decide : (1493280+1)^1000≤13148^1499) ha h
  · exact piece212 n (by omega) hb

private theorem piece214 (n : ℕ) (ha : 13065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13147
  · exact from_row newv7dddcde22b (by decide : (1290207+1)^1000≤13065^1499) ha h
  · exact piece213 n (by omega) hb

private theorem piece215 (n : ℕ) (ha : 11917≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13064
  · exact from_row Erdos142Nroot.rowvc53e58b73b (by decide : (1288691+1)^1000≤11917^1499) ha h
  · exact piece214 n (by omega) hb

private theorem piece216 (n : ℕ) (ha : 11843≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11916
  · exact from_row newve2a6e2c746 (by decide : (1005856+1)^1000≤11843^1499) ha h
  · exact piece215 n (by omega) hb

private theorem piece217 (n : ℕ) (ha : 10091≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11842
  · exact from_row Erdos142Nroot.rowve34f1ece85 (by decide : (1004301+1)^1000≤10091^1499) ha h
  · exact piece216 n (by omega) hb

private theorem piece218 (n : ℕ) (ha : 10029≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10090
  · exact from_row newv6a570587be (by decide : (868761+1)^1000≤10029^1499) ha h
  · exact piece217 n (by omega) hb

private theorem piece219 (n : ℕ) (ha : 8709≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10028
  · exact from_row Erdos142Nroot.rowvd8f4843473 (by decide : (805330+1)^1000≤8709^1499) ha h
  · exact piece218 n (by omega) hb

private theorem piece220 (n : ℕ) (ha : 8656≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8708
  · exact from_row newv0ef0ec4ace (by decide : (671955+1)^1000≤8656^1499) ha h
  · exact piece219 n (by omega) hb

private theorem piece221 (n : ℕ) (ha : 7713≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8655
  · exact from_row Erdos142Nroot.rowv9c80db4208 (by decide : (671328+1)^1000≤7713^1499) ha h
  · exact piece220 n (by omega) hb

private theorem piece222 (n : ℕ) (ha : 7667≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7712
  · exact from_row newv1c7562d7ef (by decide : (558426+1)^1000≤7667^1499) ha h
  · exact piece221 n (by omega) hb

private theorem piece223 (n : ℕ) (ha : 6806≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7666
  · exact from_row Erdos142Nroot.rowv8034244e84 (by decide : (556538+1)^1000≤6806^1499) ha h
  · exact piece222 n (by omega) hb

private theorem piece224 (n : ℕ) (ha : 6766≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6805
  · exact from_row newv176d7a52bb (by decide : (472049+1)^1000≤6766^1499) ha h
  · exact piece223 n (by omega) hb

private theorem piece225 (n : ℕ) (ha : 6093≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6765
  · exact from_row Erdos142Nroot.rowv1f79f191cd (by decide : (471392+1)^1000≤6093^1499) ha h
  · exact piece224 n (by omega) hb

private theorem piece226 (n : ℕ) (ha : 6057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6092
  · exact from_row newv51beb332f4 (by decide : (347643+1)^1000≤6057^1499) ha h
  · exact piece225 n (by omega) hb

private theorem piece227 (n : ℕ) (ha : 4928≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6056
  · exact from_row Erdos142Nroot.rowv572e592932 (by decide : (342985+1)^1000≤4928^1499) ha h
  · exact piece226 n (by omega) hb

private theorem piece228 (n : ℕ) (ha : 4900≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4927
  · exact from_row newv011ad78f7f (by decide : (260168+1)^1000≤4900^1499) ha h
  · exact piece227 n (by omega) hb

private theorem piece229 (n : ℕ) (ha : 4073≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4899
  · exact from_row Erdos142Nroot.rowv81cef8ee90 (by decide : (257760+1)^1000≤4073^1499) ha h
  · exact piece228 n (by omega) hb

private theorem piece230 (n : ℕ) (ha : 4051≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4072
  · exact from_row newvf93b6898f9 (by decide : (211072+1)^1000≤4051^1499) ha h
  · exact piece229 n (by omega) hb

private theorem piece231 (n : ℕ) (ha : 3564≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4050
  · exact from_row Erdos142Nroot.rowvb1c6fff41d (by decide : (210961+1)^1000≤3564^1499) ha h
  · exact piece230 n (by omega) hb

private theorem piece232 (n : ℕ) (ha : 3544≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3563
  · exact from_row newvad56123a3e (by decide : (181121+1)^1000≤3544^1499) ha h
  · exact piece231 n (by omega) hb

private theorem piece233 (n : ℕ) (ha : 3218≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3543
  · exact from_row Erdos142Nroot.rowvdb02ebe176 (by decide : (181020+1)^1000≤3218^1499) ha h
  · exact piece232 n (by omega) hb

private theorem piece234 (n : ℕ) (ha : 3201≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3217
  · exact from_row newv8586c0ca7d (by decide : (150777+1)^1000≤3201^1499) ha h
  · exact piece233 n (by omega) hb

private theorem piece235 (n : ℕ) (ha : 2606≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3200
  · exact from_row Erdos142Nroot.rowve40fbf654c (by decide : (131929+1)^1000≤2606^1499) ha h
  · exact piece234 n (by omega) hb

private theorem piece236 (n : ℕ) (ha : 2592≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2605
  · exact from_row newv7b05940912 (by decide : (107261+1)^1000≤2592^1499) ha h
  · exact piece235 n (by omega) hb

private theorem piece237 (n : ℕ) (ha : 2240≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2591
  · exact from_row Erdos142Nroot.rowvae24ab7c55 (by decide : (105190+1)^1000≤2240^1499) ha h
  · exact piece236 n (by omega) hb

private theorem piece238 (n : ℕ) (ha : 2229≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2239
  · exact from_row newvc5f4c201a3 (by decide : (82149+1)^1000≤2229^1499) ha h
  · exact piece237 n (by omega) hb

private theorem piece239 (n : ℕ) (ha : 1899≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2228
  · exact from_row Erdos142Nroot.rowvd2145784b4 (by decide : (82080+1)^1000≤1899^1499) ha h
  · exact piece238 n (by omega) hb

private theorem piece240 (n : ℕ) (ha : 1889≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1898
  · exact from_row newva7775f26bb (by decide : (67182+1)^1000≤1889^1499) ha h
  · exact piece239 n (by omega) hb

private theorem piece241 (n : ℕ) (ha : 1658≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1888
  · exact from_row Erdos142Nroot.rowvfa197a3398 (by decide : (66990+1)^1000≤1658^1499) ha h
  · exact piece240 n (by omega) hb

private theorem piece242 (n : ℕ) (ha : 1650≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1657
  · exact from_row newv826f5901d8 (by decide : (52590+1)^1000≤1650^1499) ha h
  · exact piece241 n (by omega) hb

private theorem piece243 (n : ℕ) (ha : 1409≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1649
  · exact from_row Erdos142Nroot.rowva2a3744313 (by decide : (52488+1)^1000≤1409^1499) ha h
  · exact piece242 n (by omega) hb

private theorem piece244 (n : ℕ) (ha : 1232≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1408
  · exact from_row newv8827b7bb01 (by decide : (42920+1)^1000≤1232^1499) ha h
  · exact piece243 n (by omega) hb

private theorem piece245 (n : ℕ) (ha : 1037≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1231
  · exact from_row newv538bb0884d (by decide : (33140+1)^1000≤1037^1499) ha h
  · exact piece244 n (by omega) hb

private theorem piece246 (n : ℕ) (ha : 1032≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1036
  · exact from_row newv94eb592084 (by decide : (26031+1)^1000≤1032^1499) ha h
  · exact piece245 n (by omega) hb

private theorem piece247 (n : ℕ) (ha : 882≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1031
  · exact from_row Erdos142Nroot.rowvcf9f004b38 (by decide : (25990+1)^1000≤882^1499) ha h
  · exact piece246 n (by omega) hb

private theorem piece248 (n : ℕ) (ha : 878≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤881
  · exact from_row newv1127533326 (by decide : (21965+1)^1000≤878^1499) ha h
  · exact piece247 n (by omega) hb

private theorem piece249 (n : ℕ) (ha : 747≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤877
  · exact from_row Erdos142Nroot.rowv0bf040b83e (by decide : (20261+1)^1000≤747^1499) ha h
  · exact piece248 n (by omega) hb

private theorem piece250 (n : ℕ) (ha : 744≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤746
  · exact from_row newv281ecbb123 (by decide : (15793+1)^1000≤744^1499) ha h
  · exact piece249 n (by omega) hb

private theorem piece251 (n : ℕ) (ha : 632≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤743
  · exact from_row Erdos142Nroot.rowv34e5366707 (by decide : (15775+1)^1000≤632^1499) ha h
  · exact piece250 n (by omega) hb

private theorem piece252 (n : ℕ) (ha : 501≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤631
  · exact from_row newvb0df052e0a (by decide : (11140+1)^1000≤501^1499) ha h
  · exact piece251 n (by omega) hb

private theorem piece253 (n : ℕ) (ha : 499≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤500
  · exact from_row newvbc4a068085 (by decide : (8227+1)^1000≤499^1499) ha h
  · exact piece252 n (by omega) hb

private theorem piece254 (n : ℕ) (ha : 409≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤498
  · exact from_row Erdos142Nroot.rowv35c02858ab (by decide : (8209+1)^1000≤409^1499) ha h
  · exact piece253 n (by omega) hb

private theorem piece255 (n : ℕ) (ha : 364≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤408
  · exact from_row newv29fd3b847c (by decide : (6895+1)^1000≤364^1499) ha h
  · exact piece254 n (by omega) hb

private theorem piece256 (n : ℕ) (ha : 310≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤363
  · exact from_row newv9530a9ecfb (by decide : (5420+1)^1000≤310^1499) ha h
  · exact piece255 n (by omega) hb

private theorem piece257 (n : ℕ) (ha : 241≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤309
  · exact from_row newvb5ee24ab66 (by decide : (3707+1)^1000≤241^1499) ha h
  · exact piece256 n (by omega) hb

private theorem piece258 (n : ℕ) (ha : 196≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤240
  · exact from_row newv439b9bd144 (by decide : (2714+1)^1000≤196^1499) ha h
  · exact piece257 n (by omega) hb

private theorem piece259 (n : ℕ) (ha : 171≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤195
  · exact from_row newvdd8da2f3e8 (by decide : (2223+1)^1000≤171^1499) ha h
  · exact piece258 n (by omega) hb

private theorem piece260 (n : ℕ) (ha : 148≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤170
  · exact from_row newv89565fab33 (by decide : (1786+1)^1000≤148^1499) ha h
  · exact piece259 n (by omega) hb

private theorem piece261 (n : ℕ) (ha : 115≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤147
  · exact from_row seed147 (by decide : (1223+1)^1000≤115^1499) ha h
  · exact piece260 n (by omega) hb

private theorem piece262 (n : ℕ) (ha : 91≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤114
  · exact from_row seed114 (by decide : (863+1)^1000≤91^1499) ha h
  · exact piece261 n (by omega) hb

private theorem piece263 (n : ℕ) (ha : 77≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤90
  · exact from_row seed90 (by decide : (662+1)^1000≤77^1499) ha h
  · exact piece262 n (by omega) hb

private theorem piece264 (n : ℕ) (ha : 60≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤76
  · exact from_row seed76 (by decide : (456+1)^1000≤60^1499) ha h
  · exact piece263 n (by omega) hb

private theorem piece265 (n : ℕ) (ha : 48≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59
  · exact from_row seed59 (by decide : (323+1)^1000≤48^1499) ha h
  · exact piece264 n (by omega) hb

private theorem piece266 (n : ℕ) (ha : 39≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤47
  · exact from_row seed47 (by decide : (238+1)^1000≤39^1499) ha h
  · exact piece265 n (by omega) hb

private theorem piece267 (n : ℕ) (ha : 31≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤38
  · exact from_row seed38 (by decide : (164+1)^1000≤31^1499) ha h
  · exact piece266 n (by omega) hb

private theorem piece268 (n : ℕ) (ha : 24≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤30
  · exact from_row seed30 (by decide : (113+1)^1000≤24^1499) ha h
  · exact piece267 n (by omega) hb

private theorem piece269 (n : ℕ) (ha : 19≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23
  · exact from_row seed23 (by decide : (81+1)^1000≤19^1499) ha h
  · exact piece268 n (by omega) hb

private theorem piece270 (n : ℕ) (ha : 15≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18
  · exact from_row seed18 (by decide : (53+1)^1000≤15^1499) ha h
  · exact piece269 n (by omega) hb

private theorem piece271 (n : ℕ) (ha : 11≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14
  · exact from_row seed14 (by decide : (35+1)^1000≤11^1499) ha h
  · exact piece270 n (by omega) hb

private theorem piece272 (n : ℕ) (ha : 9≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10
  · exact from_row seed10 (by decide : (23+1)^1000≤9^1499) ha h
  · exact piece271 n (by omega) hb

private theorem piece273 (n : ℕ) (ha : 6≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8
  · exact from_row seed8 (by decide : (13+1)^1000≤6^1499) ha h
  · exact piece272 n (by omega) hb

private theorem piece274 (n : ℕ) (ha : 5≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5
  · exact from_row seed5 (by decide : (8+1)^1000≤5^1499) ha h
  · exact piece273 n (by omega) hb

private theorem piece275 (n : ℕ) (ha : 3≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4
  · exact from_row seed4 (by decide : (4+1)^1000≤3^1499) ha h
  · exact piece274 n (by omega) hb

private theorem piece276 (n : ℕ) (ha : 2≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2
  · exact from_row seed2 (by decide : (1+1)^1000≤2^1499) ha h
  · exact piece275 n (by omega) hb

private theorem piece277 (n : ℕ) (ha : 1≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1
  · exact from_row seed1 (by decide : (0+1)^1000≤1^1499) ha h
  · exact piece276 n (by omega) hb

theorem finite_bound (n : ℕ) (hn : 1≤n) (hi : n≤2409308504186880) : Bound n := piece277 n hn hi
end Erdos142Refined
