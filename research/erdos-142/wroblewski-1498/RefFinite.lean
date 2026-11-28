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
import RefSphere9
import RefSphere10
import RefSphere11
import RefSphere12
import RefSphere13

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
def Bound (n : ℕ) : Prop := ∃ w, Pack n w ∧ (w+1)^500≤n^749

private theorem from_row {n k w a : ℕ} (row : Pack k w) (h : (w+1)^500≤a^749) (lo : a≤n) (hi : n≤k) : Bound n :=
  ⟨w,pack_shrink row hi,h.trans (Nat.pow_le_pow_left lo 749)⟩

private theorem piece1 (n : ℕ) (ha : 351253712838657≤n) (hb : n≤2409308504186880) : Bound n := by
  exact from_row capv41afb44d0d (by decide : (6107848440795323125312+1)^500≤351253712838657^749) ha (by omega)

private theorem piece2 (n : ℕ) (ha : 26331743916033≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤351253712838656
  · exact from_row capve0751f8836 (by decide : (126133521131075554687+1)^500≤26331743916033^749) ha h
  · exact piece1 n (by omega) hb

private theorem piece3 (n : ℕ) (ha : 3049174018049≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26331743916032
  · exact from_row capv1b9868f528 (by decide : (4985998727179855612+1)^500≤3049174018049^749) ha h
  · exact piece2 n (by omega) hb

private theorem piece4 (n : ℕ) (ha : 522919591937≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3049174018048
  · exact from_row capv9b98ce05d8 (by decide : (346666176133506859+1)^500≤522919591937^749) ha h
  · exact piece3 n (by omega) hb

private theorem piece5 (n : ℕ) (ha : 119425036289≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤522919591936
  · exact from_row capv8349b89bf7 (by decide : (37870914381835937+1)^500≤119425036289^749) ha h
  · exact piece4 n (by omega) hb

private theorem piece6 (n : ℕ) (ha : 34835834881≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤119425036288
  · exact from_row capve12ac6c784 (by decide : (6177053052487358+1)^500≤34835834881^749) ha h
  · exact piece5 n (by omega) hb

private theorem piece7 (n : ℕ) (ha : 12233705473≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤34835834880
  · exact from_row capv473f99c60f (by decide : (1246785576215863+1)^500≤12233705473^749) ha h
  · exact piece6 n (by omega) hb

private theorem piece8 (n : ℕ) (ha : 5058395137≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12233705472
  · exact from_row capvbcb9c60bf9 (by decide : (325108055394071+1)^500≤5058395137^749) ha h
  · exact piece7 n (by omega) hb

private theorem piece9 (n : ℕ) (ha : 2341699585≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5058395136
  · exact from_row capvf77963ee42 (by decide : (102945566047324+1)^500≤2341699585^749) ha h
  · exact piece8 n (by omega) hb

private theorem piece10 (n : ℕ) (ha : 1255403521≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2341699584
  · exact from_row capv09e7186491 (by decide : (39336170443024+1)^500≤1255403521^749) ha h
  · exact piece9 n (by omega) hb

private theorem piece11 (n : ℕ) (ha : 731949057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1255403520
  · exact from_row capv4f659c8df4 (by decide : (17862732942187+1)^500≤731949057^749) ha h
  · exact piece10 n (by omega) hb

private theorem piece12 (n : ℕ) (ha : 447000577≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤731949056
  · exact from_row capv57680bc718 (by decide : (8789433398437+1)^500≤447000577^749) ha h
  · exact piece11 n (by omega) hb

private theorem piece13 (n : ℕ) (ha : 282006529≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤447000576
  · exact from_row capvcee4742d0a (by decide : (4324877929687+1)^500≤282006529^749) ha h
  · exact piece12 n (by omega) hb

private theorem piece14 (n : ℕ) (ha : 192757761≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤282006528
  · exact from_row capv56f18f7cd1 (by decide : (2420157733342+1)^500≤192757761^749) ha h
  · exact piece13 n (by omega) hb

private theorem piece15 (n : ℕ) (ha : 136609793≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤192757760
  · exact from_row capv6ebc8dedce (by decide : (1508408559562+1)^500≤136609793^749) ha h
  · exact piece14 n (by omega) hb

private theorem piece16 (n : ℕ) (ha : 103578625≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤136609792
  · exact from_row capva3870d6445 (by decide : (998590847138+1)^500≤103578625^749) ha h
  · exact piece15 n (by omega) hb

private theorem piece17 (n : ℕ) (ha : 81773057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤103578624
  · exact from_row Erdos142Nroot.seedRow39 (by decide : (709322695312+1)^500≤81773057^749) ha h
  · exact piece16 n (by omega) hb

private theorem piece18 (n : ℕ) (ha : 70687745≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤81773056
  · exact from_row capv1b82568c1d (by decide : (507689081325+1)^500≤70687745^749) ha h
  · exact piece17 n (by omega) hb

private theorem piece19 (n : ℕ) (ha : 58752001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤70687744
  · exact from_row capvc13acd82f1 (by decide : (419395328051+1)^500≤58752001^749) ha h
  · exact piece18 n (by omega) hb

private theorem piece20 (n : ℕ) (ha : 46836737≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤58752000
  · exact from_row capv9f2d2b61e5 (by decide : (288325195312+1)^500≤46836737^749) ha h
  · exact piece19 n (by omega) hb

private theorem piece21 (n : ℕ) (ha : 41322497≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤46836736
  · exact from_row capvf43b33d8c4 (by decide : (236429074965+1)^500≤41322497^749) ha h
  · exact piece20 n (by omega) hb

private theorem piece22 (n : ℕ) (ha : 35692545≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤41322496
  · exact from_row Erdos142Nroot.seedRow35 (by decide : (194530684507+1)^500≤35692545^749) ha h
  · exact piece21 n (by omega) hb

private theorem piece23 (n : ℕ) (ha : 30052353≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤35692544
  · exact from_row capvd4334d0ab9 (by decide : (155054882812+1)^500≤30052353^749) ha h
  · exact piece22 n (by omega) hb

private theorem piece24 (n : ℕ) (ha : 27611137≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤30052352
  · exact from_row capve15d5733b6 (by decide : (127376722807+1)^500≤27611137^749) ha h
  · exact piece23 n (by omega) hb

private theorem piece25 (n : ℕ) (ha : 24840705≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤27611136
  · exact from_row Erdos142Nroot.seedRow33 (by decide : (113706914062+1)^500≤24840705^749) ha h
  · exact piece24 n (by omega) hb

private theorem piece26 (n : ℕ) (ha : 23623681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤24840704
  · exact from_row capvfaba64515f (by decide : (100560570637+1)^500≤23623681^749) ha h
  · exact piece25 n (by omega) hb

private theorem piece27 (n : ℕ) (ha : 21863425≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23623680
  · exact from_row Erdos142Nroot.seedRow32 (by decide : (90780986103+1)^500≤21863425^749) ha h
  · exact piece26 n (by omega) hb

private theorem piece28 (n : ℕ) (ha : 20594177≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤21863424
  · exact from_row capv883429290a (by decide : (83385070312+1)^500≤20594177^749) ha h
  · exact piece27 n (by omega) hb

private theorem piece29 (n : ℕ) (ha : 18889127≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20594176
  · exact from_row Erdos142Nroot.seedRow31 (by decide : (79389924187+1)^500≤18889127^749) ha h
  · exact piece28 n (by omega) hb

private theorem piece30 (n : ℕ) (ha : 18780161≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18889126
  · exact from_row newvf4170e1ec5 (by decide : (75597584437+1)^500≤18780161^749) ha h
  · exact piece29 n (by omega) hb

private theorem piece31 (n : ℕ) (ha : 17927169≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18780160
  · exact from_row Erdos142Nroot.seedRow30 (by decide : (72358945312+1)^500≤17927169^749) ha h
  · exact piece30 n (by omega) hb

private theorem piece32 (n : ℕ) (ha : 17494017≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17927168
  · exact from_row capv1705e98e58 (by decide : (70479492187+1)^500≤17494017^749) ha h
  · exact piece31 n (by omega) hb

private theorem piece33 (n : ℕ) (ha : 17368065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17494016
  · exact from_row weakv6651d2ab8f (by decide : (69954514987+1)^500≤17368065^749) ha h
  · exact piece32 n (by omega) hb

private theorem piece34 (n : ℕ) (ha : 16521217≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17368064
  · exact from_row Erdos142Nroot.seedRow29 (by decide : (62676255937+1)^500≤16521217^749) ha h
  · exact piece33 n (by omega) hb

private theorem piece35 (n : ℕ) (ha : 15777793≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16521216
  · exact from_row capv145fc04130 (by decide : (57769718429+1)^500≤15777793^749) ha h
  · exact piece34 n (by omega) hb

private theorem piece36 (n : ℕ) (ha : 15258778≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤15777792
  · exact from_row Erdos142Nroot.seedRow27 (by decide : (57665039062+1)^500≤15258778^749) ha h
  · exact piece35 n (by omega) hb

private theorem piece37 (n : ℕ) (ha : 15105712≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤15258777
  · exact from_row newv6f668e4bb4 (by decide : (56323797277+1)^500≤15105712^749) ha h
  · exact piece36 n (by omega) hb

private theorem piece38 (n : ℕ) (ha : 14989313≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤15105711
  · exact from_row newv6a907e4478 (by decide : (56006060965+1)^500≤14989313^749) ha h
  · exact piece37 n (by omega) hb

private theorem piece39 (n : ℕ) (ha : 14457857≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14989312
  · exact from_row weakva74ed6f9d4 (by decide : (52995361534+1)^500≤14457857^749) ha h
  · exact piece38 n (by omega) hb

private theorem piece40 (n : ℕ) (ha : 14064641≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14457856
  · exact from_row Erdos142Nroot.seedRow20 (by decide : (49481254687+1)^500≤14064641^749) ha h
  · exact piece39 n (by omega) hb

private theorem piece41 (n : ℕ) (ha : 13555713≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14064640
  · exact from_row weakva4d7782719 (by decide : (47266133260+1)^500≤13555713^749) ha h
  · exact piece40 n (by omega) hb

private theorem piece42 (n : ℕ) (ha : 12829185≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13555712
  · exact from_row weakv4f7da67678 (by decide : (44401519123+1)^500≤12829185^749) ha h
  · exact piece41 n (by omega) hb

private theorem piece43 (n : ℕ) (ha : 12627969≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12829184
  · exact from_row capv762121a141 (by decide : (42883754062+1)^500≤12627969^749) ha h
  · exact piece42 n (by omega) hb

private theorem piece44 (n : ℕ) (ha : 12494849≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12627968
  · exact from_row Erdos142Nroot.seedRow18 (by decide : (42443920687+1)^500≤12494849^749) ha h
  · exact piece43 n (by omega) hb

private theorem piece45 (n : ℕ) (ha : 12435457≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12494848
  · exact from_row weakv3e84cd8ae8 (by decide : (42287695312+1)^500≤12435457^749) ha h
  · exact piece44 n (by omega) hb

private theorem piece46 (n : ℕ) (ha : 11719681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12435456
  · exact from_row weakv3bb59ad07d (by decide : (38263060258+1)^500≤11719681^749) ha h
  · exact piece45 n (by omega) hb

private theorem piece47 (n : ℕ) (ha : 11135361≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11719680
  · exact from_row weakv3a06d54b2c (by decide : (35807676712+1)^500≤11135361^749) ha h
  · exact piece46 n (by omega) hb

private theorem piece48 (n : ℕ) (ha : 10927105≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11135360
  · exact from_row Erdos142Nroot.seedRow14 (by decide : (34403864062+1)^500≤10927105^749) ha h
  · exact piece47 n (by omega) hb

private theorem piece49 (n : ℕ) (ha : 10468865≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10927104
  · exact from_row weakv0b3708c140 (by decide : (31797506812+1)^500≤10468865^749) ha h
  · exact piece48 n (by omega) hb

private theorem piece50 (n : ℕ) (ha : 10048012≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10468864
  · exact from_row Erdos142Nroot.seedRow12 (by decide : (30840117187+1)^500≤10048012^749) ha h
  · exact piece49 n (by omega) hb

private theorem piece51 (n : ℕ) (ha : 9928410≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10048011
  · exact from_row newv173da102ff (by decide : (26911156288+1)^500≤9928410^749) ha h
  · exact piece50 n (by omega) hb

private theorem piece52 (n : ℕ) (ha : 9125889≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤9928409
  · exact from_row newv5efa6128eb (by decide : (26641714855+1)^500≤9125889^749) ha h
  · exact piece51 n (by omega) hb

private theorem piece53 (n : ℕ) (ha : 8747009≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤9125888
  · exact from_row Erdos142Nroot.seedRow07 (by decide : (24347460937+1)^500≤8747009^749) ha h
  · exact piece52 n (by omega) hb

private theorem piece54 (n : ℕ) (ha : 8423937≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8747008
  · exact from_row weakv79845664be (by decide : (23318171662+1)^500≤8423937^749) ha h
  · exact piece53 n (by omega) hb

private theorem piece55 (n : ℕ) (ha : 8071937≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8423936
  · exact from_row weakv5b78c10739 (by decide : (22122367987+1)^500≤8071937^749) ha h
  · exact piece54 n (by omega) hb

private theorem piece56 (n : ℕ) (ha : 8000001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8071936
  · exact from_row Erdos142Nroot.seedRow03 (by decide : (21101132812+1)^500≤8000001^749) ha h
  · exact piece55 n (by omega) hb

private theorem piece57 (n : ℕ) (ha : 7616001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8000000
  · exact from_row newv1f55810604 (by decide : (19876499429+1)^500≤7616001^749) ha h
  · exact piece56 n (by omega) hb

private theorem piece58 (n : ℕ) (ha : 7296001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7616000
  · exact from_row newv830d494652 (by decide : (19044624429+1)^500≤7296001^749) ha h
  · exact piece57 n (by omega) hb

private theorem piece59 (n : ℕ) (ha : 7040001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7296000
  · exact from_row Erdos142Nroot.rowv53222e6dd5 (by decide : (17963186929+1)^500≤7040001^749) ha h
  · exact piece58 n (by omega) hb

private theorem piece60 (n : ℕ) (ha : 6912001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7040000
  · exact from_row newv5042793fa7 (by decide : (17484858804+1)^500≤6912001^749) ha h
  · exact piece59 n (by omega) hb

private theorem piece61 (n : ℕ) (ha : 6720001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6912000
  · exact from_row newv1945b4a883 (by decide : (16819358804+1)^500≤6720001^749) ha h
  · exact piece60 n (by omega) hb

private theorem piece62 (n : ℕ) (ha : 6614017≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6720000
  · exact from_row Erdos142Nroot.rowv59ebe1d185 (by decide : (16382624429+1)^500≤6614017^749) ha h
  · exact piece61 n (by omega) hb

private theorem piece63 (n : ℕ) (ha : 6528001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6614016
  · exact from_row weakv39d5051fae (by decide : (16143349612+1)^500≤6528001^749) ha h
  · exact piece62 n (by omega) hb

private theorem piece64 (n : ℕ) (ha : 6511617≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6528000
  · exact from_row newv945bb40708 (by decide : (15966686929+1)^500≤6511617^749) ha h
  · exact piece63 n (by omega) hb

private theorem piece65 (n : ℕ) (ha : 6324097≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6511616
  · exact from_row weakv3583f5f404 (by decide : (15346147162+1)^500≤6324097^749) ha h
  · exact piece64 n (by omega) hb

private theorem piece66 (n : ℕ) (ha : 6264321≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6324096
  · exact from_row capvf590112aec (by decide : (15092813939+1)^500≤6264321^749) ha h
  · exact piece65 n (by omega) hb

private theorem piece67 (n : ℕ) (ha : 6121473≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6264320
  · exact from_row weakvdf568a62d7 (by decide : (14469224467+1)^500≤6121473^749) ha h
  · exact piece66 n (by omega) hb

private theorem piece68 (n : ℕ) (ha : 5959681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6121472
  · exact from_row capv4dd219aae3 (by decide : (14095898437+1)^500≤5959681^749) ha h
  · exact piece67 n (by omega) hb

private theorem piece69 (n : ℕ) (ha : 5651457≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5959680
  · exact from_row capvfba08a9d75 (by decide : (12968712300+1)^500≤5651457^749) ha h
  · exact piece68 n (by omega) hb

private theorem piece70 (n : ℕ) (ha : 5529601≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5651456
  · exact from_row weakv0aa17eb406 (by decide : (12539994538+1)^500≤5529601^749) ha h
  · exact piece69 n (by omega) hb

private theorem piece71 (n : ℕ) (ha : 5345879≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5529600
  · exact from_row Erdos142Nroot.rowv38b3fe95f5 (by decide : (11983195145+1)^500≤5345879^749) ha h
  · exact piece70 n (by omega) hb

private theorem piece72 (n : ℕ) (ha : 5307828≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5345878
  · exact from_row newv396ec464a8 (by decide : (11855648908+1)^500≤5307828^749) ha h
  · exact piece71 n (by omega) hb

private theorem piece73 (n : ℕ) (ha : 5307393≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5307827
  · exact from_row newv5b8d9bdfa5 (by decide : (11821110076+1)^500≤5307393^749) ha h
  · exact piece72 n (by omega) hb

private theorem piece74 (n : ℕ) (ha : 5283329≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5307392
  · exact from_row weakv92aa3f45a1 (by decide : (11253841252+1)^500≤5283329^749) ha h
  · exact piece73 n (by omega) hb

private theorem piece75 (n : ℕ) (ha : 5120001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5283328
  · exact from_row weakve9e0f259c6 (by decide : (11020429687+1)^500≤5120001^749) ha h
  · exact piece74 n (by omega) hb

private theorem piece76 (n : ℕ) (ha : 4864001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5120000
  · exact from_row Erdos142Nroot.rowv9592499ac8 (by decide : (9977186929+1)^500≤4864001^749) ha h
  · exact piece75 n (by omega) hb

private theorem piece77 (n : ℕ) (ha : 4608001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4864000
  · exact from_row newv32773b6ea1 (by decide : (9498858804+1)^500≤4608001^749) ha h
  · exact piece76 n (by omega) hb

private theorem piece78 (n : ℕ) (ha : 4352001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4608000
  · exact from_row newvd42a3613e5 (by decide : (8791765054+1)^500≤4352001^749) ha h
  · exact piece77 n (by omega) hb

private theorem piece79 (n : ℕ) (ha : 4224001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4352000
  · exact from_row newv2fc145b9fb (by decide : (8417421304+1)^500≤4224001^749) ha h
  · exact piece78 n (by omega) hb

private theorem piece80 (n : ℕ) (ha : 4160001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4224000
  · exact from_row newvfdf576d7a1 (by decide : (8126265054+1)^500≤4160001^749) ha h
  · exact piece79 n (by omega) hb

private theorem piece81 (n : ℕ) (ha : 4096001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4160000
  · exact from_row Erdos142Nroot.rowvfdef1af029 (by decide : (7959890054+1)^500≤4096001^749) ha h
  · exact piece80 n (by omega) hb

private theorem piece82 (n : ℕ) (ha : 3968001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4096000
  · exact from_row newv39f77a29fd (by decide : (7585546304+1)^500≤3968001^749) ha h
  · exact piece81 n (by omega) hb

private theorem piece83 (n : ℕ) (ha : 3776001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3968000
  · exact from_row newv01939a3d74 (by decide : (7086421304+1)^500≤3776001^749) ha h
  · exact piece82 n (by omega) hb

private theorem piece84 (n : ℕ) (ha : 3648001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3776000
  · exact from_row Erdos142Nroot.rowv2c50c8bc5b (by decide : (6732874429+1)^500≤3648001^749) ha h
  · exact piece83 n (by omega) hb

private theorem piece85 (n : ℕ) (ha : 3584001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3648000
  · exact from_row newvc06c7d1efd (by decide : (6545702554+1)^500≤3584001^749) ha h
  · exact piece84 n (by omega) hb

private theorem piece86 (n : ℕ) (ha : 3456001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3584000
  · exact from_row Erdos142Nroot.rowvbbec8a0df1 (by decide : (6212952554+1)^500≤3456001^749) ha h
  · exact piece85 n (by omega) hb

private theorem piece87 (n : ℕ) (ha : 3392001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3456000
  · exact from_row newv02e4f4311f (by decide : (5942593179+1)^500≤3392001^749) ha h
  · exact piece86 n (by omega) hb

private theorem piece88 (n : ℕ) (ha : 3255809≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3392000
  · exact from_row Erdos142Nroot.rowv961b580da2 (by decide : (5651436929+1)^500≤3255809^749) ha h
  · exact piece87 n (by omega) hb

private theorem piece89 (n : ℕ) (ha : 3072001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3255808
  · exact from_row weakv727fe9f253 (by decide : (5115382387+1)^500≤3072001^749) ha h
  · exact piece88 n (by omega) hb

private theorem piece90 (n : ℕ) (ha : 3025601≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3072000
  · exact from_row newvddc5bd0511 (by decide : (5089921304+1)^500≤3025601^749) ha h
  · exact piece89 n (by omega) hb

private theorem piece91 (n : ℕ) (ha : 3009588≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3025600
  · exact from_row newvf63c9eae49 (by decide : (5067611929+1)^500≤3009588^749) ha h
  · exact piece90 n (by omega) hb

private theorem piece92 (n : ℕ) (ha : 3008001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3009587
  · exact from_row newvbf69d940ff (by decide : (5058990598+1)^500≤3008001^749) ha h
  · exact piece91 n (by omega) hb

private theorem piece93 (n : ℕ) (ha : 3004929≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3008000
  · exact from_row Erdos142Nroot.rowv6df0cad2ba (by decide : (4965140054+1)^500≤3004929^749) ha h
  · exact piece92 n (by omega) hb

private theorem piece94 (n : ℕ) (ha : 2947585≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3004928
  · exact from_row weakvc43f16198d (by decide : (4823074822+1)^500≤2947585^749) ha h
  · exact piece93 n (by omega) hb

private theorem piece95 (n : ℕ) (ha : 2886657≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2947584
  · exact from_row weakvfe69685aac (by decide : (4608715941+1)^500≤2886657^749) ha h
  · exact piece94 n (by omega) hb

private theorem piece96 (n : ℕ) (ha : 2764801≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2886656
  · exact from_row weakv3accd3d4e2 (by decide : (4394357060+1)^500≤2764801^749) ha h
  · exact piece95 n (by omega) hb

private theorem piece97 (n : ℕ) (ha : 2592001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2764800
  · exact from_row Erdos142Nroot.rowvda3b28b7c2 (by decide : (4042343270+1)^500≤2592001^749) ha h
  · exact piece96 n (by omega) hb

private theorem piece98 (n : ℕ) (ha : 2560001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2592000
  · exact from_row newv2fcabbcbc3 (by decide : (3957854745+1)^500≤2560001^749) ha h
  · exact piece97 n (by omega) hb

private theorem piece99 (n : ℕ) (ha : 2496001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2560000
  · exact from_row Erdos142Nroot.rowva107f36700 (by decide : (3613343179+1)^500≤2496001^749) ha h
  · exact piece98 n (by omega) hb

private theorem piece100 (n : ℕ) (ha : 2368001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2496000
  · exact from_row newv7febcfc8dd (by decide : (3509358804+1)^500≤2368001^749) ha h
  · exact piece99 n (by omega) hb

private theorem piece101 (n : ℕ) (ha : 2304001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2368000
  · exact from_row newv75369ec1eb (by decide : (3384577554+1)^500≤2304001^749) ha h
  · exact piece100 n (by omega) hb

private theorem piece102 (n : ℕ) (ha : 2246401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2304000
  · exact from_row Erdos142Nroot.rowvc2d31dfb68 (by decide : (3259796304+1)^500≤2246401^749) ha h
  · exact piece101 n (by omega) hb

private theorem piece103 (n : ℕ) (ha : 2241614≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2246400
  · exact from_row newv89ab4b49e3 (by decide : (3259418179+1)^500≤2241614^749) ha h
  · exact piece102 n (by omega) hb

private theorem piece104 (n : ℕ) (ha : 2240001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2241613
  · exact from_row newvf7e9c95145 (by decide : (3244388172+1)^500≤2240001^749) ha h
  · exact piece103 n (by omega) hb

private theorem piece105 (n : ℕ) (ha : 2176001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2240000
  · exact from_row Erdos142Nroot.rowv312e05bf64 (by decide : (3114218179+1)^500≤2176001^749) ha h
  · exact piece104 n (by omega) hb

private theorem piece106 (n : ℕ) (ha : 2125708≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2176000
  · exact from_row Erdos142Nroot.rowv1b10c0ec14 (by decide : (3010233804+1)^500≤2125708^749) ha h
  · exact piece105 n (by omega) hb

private theorem piece107 (n : ℕ) (ha : 2112001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2125707
  · exact from_row newvb4375730ca (by decide : (2945338553+1)^500≤2112001^749) ha h
  · exact piece106 n (by omega) hb

private theorem piece108 (n : ℕ) (ha : 2048001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2112000
  · exact from_row Erdos142Nroot.rowv793e95379a (by decide : (2843858804+1)^500≤2048001^749) ha h
  · exact piece107 n (by omega) hb

private theorem piece109 (n : ℕ) (ha : 1920001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2048000
  · exact from_row Erdos142Nroot.rowv4e09b08fb2 (by decide : (2531905679+1)^500≤1920001^749) ha h
  · exact piece108 n (by omega) hb

private theorem piece110 (n : ℕ) (ha : 1856001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1920000
  · exact from_row Erdos142Nroot.rowva6c7b2f3a2 (by decide : (2365530679+1)^500≤1856001^749) ha h
  · exact piece109 n (by omega) hb

private theorem piece111 (n : ℕ) (ha : 1792001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1856000
  · exact from_row newve4caea2eaa (by decide : (2303140054+1)^500≤1792001^749) ha h
  · exact piece110 n (by omega) hb

private theorem piece112 (n : ℕ) (ha : 1728001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1792000
  · exact from_row Erdos142Nroot.rowvc572fb6ee2 (by decide : (2157561929+1)^500≤1728001^749) ha h
  · exact piece111 n (by omega) hb

private theorem piece113 (n : ℕ) (ha : 1664001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1728000
  · exact from_row Erdos142Nroot.rowv17190adc99 (by decide : (2074374429+1)^500≤1664001^749) ha h
  · exact piece112 n (by omega) hb

private theorem piece114 (n : ℕ) (ha : 1622401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1664000
  · exact from_row Erdos142Nroot.rowv343677eeae (by decide : (1970390054+1)^500≤1622401^749) ha h
  · exact piece113 n (by omega) hb

private theorem piece115 (n : ℕ) (ha : 1601716≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1622400
  · exact from_row newv77d892ff28 (by decide : (1970011929+1)^500≤1601716^749) ha h
  · exact piece114 n (by omega) hb

private theorem piece116 (n : ℕ) (ha : 1600001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1601715
  · exact from_row newv4743a9f5e3 (by decide : (1954982878+1)^500≤1600001^749) ha h
  · exact piece115 n (by omega) hb

private theorem piece117 (n : ℕ) (ha : 1587201≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1600000
  · exact from_row newv230b16ad85 (by decide : (1907999429+1)^500≤1587201^749) ha h
  · exact piece116 n (by omega) hb

private theorem piece118 (n : ℕ) (ha : 1547521≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1587200
  · exact from_row Erdos142Nroot.rowv4f0b75e9d5 (by decide : (1859599429+1)^500≤1547521^749) ha h
  · exact piece117 n (by omega) hb

private theorem piece119 (n : ℕ) (ha : 1541173≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1547520
  · exact from_row newv83b03ee12a (by decide : (1859521329+1)^500≤1541173^749) ha h
  · exact piece118 n (by omega) hb

private theorem piece120 (n : ℕ) (ha : 1536001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1541172
  · exact from_row newvbc31e39111 (by decide : (1842159318+1)^500≤1536001^749) ha h
  · exact piece119 n (by omega) hb

private theorem piece121 (n : ℕ) (ha : 1488001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1536000
  · exact from_row Erdos142Nroot.rowvc1cda936ed (by decide : (1741624429+1)^500≤1488001^749) ha h
  · exact piece120 n (by omega) hb

private theorem piece122 (n : ℕ) (ha : 1472841≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1488000
  · exact from_row newvab4aa08937 (by decide : (1737389429+1)^500≤1472841^749) ha h
  · exact piece121 n (by omega) hb

private theorem piece123 (n : ℕ) (ha : 1472001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1472840
  · exact from_row newvf16d85bd0c (by decide : (1726167504+1)^500≤1472001^749) ha h
  · exact piece122 n (by omega) hb

private theorem piece124 (n : ℕ) (ha : 1451623≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1472000
  · exact from_row Erdos142Nroot.rowv32c4db8183 (by decide : (1700030679+1)^500≤1451623^749) ha h
  · exact piece123 n (by omega) hb

private theorem piece125 (n : ℕ) (ha : 1437699≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1451622
  · exact from_row newvccad33b881 (by decide : (1673894298+1)^500≤1437699^749) ha h
  · exact piece124 n (by omega) hb

private theorem piece126 (n : ℕ) (ha : 1435905≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1437698
  · exact from_row newv2e1136bb2d (by decide : (1670659457+1)^500≤1435905^749) ha h
  · exact piece125 n (by omega) hb

private theorem piece127 (n : ℕ) (ha : 1426049≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1435904
  · exact from_row sparsevda44c40a9a (by decide : (1646665949+1)^500≤1426049^749) ha h
  · exact piece126 n (by omega) hb

private theorem piece128 (n : ℕ) (ha : 1416193≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1426048
  · exact from_row sparsev9a07a5c686 (by decide : (1627178778+1)^500≤1416193^749) ha h
  · exact piece127 n (by omega) hb

private theorem piece129 (n : ℕ) (ha : 1408001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1416192
  · exact from_row weakv3a7bce2eda (by decide : (1607691607+1)^500≤1408001^749) ha h
  · exact piece128 n (by omega) hb

private theorem piece130 (n : ℕ) (ha : 1382401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1408000
  · exact from_row Erdos142Nroot.rowvd682ba58b9 (by decide : (1533655679+1)^500≤1382401^749) ha h
  · exact piece129 n (by omega) hb

private theorem piece131 (n : ℕ) (ha : 1330561≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1382400
  · exact from_row newv3169df3fb0 (by decide : (1395392645+1)^500≤1330561^749) ha h
  · exact piece130 n (by omega) hb

private theorem piece132 (n : ℕ) (ha : 1261441≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1330560
  · exact from_row newv83ad0ff561 (by decide : (1372933670+1)^500≤1261441^749) ha h
  · exact piece131 n (by omega) hb

private theorem piece133 (n : ℕ) (ha : 1216001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1261440
  · exact from_row newv8462e3acde (by decide : (1303417795+1)^500≤1216001^749) ha h
  · exact piece132 n (by omega) hb

private theorem piece134 (n : ℕ) (ha : 1152001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1216000
  · exact from_row newv06e925660d (by decide : (1200905679+1)^500≤1152001^749) ha h
  · exact piece133 n (by omega) hb

private theorem piece135 (n : ℕ) (ha : 1123999≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1152000
  · exact from_row newv2483e952a2 (by decide : (1117718179+1)^500≤1123999^749) ha h
  · exact piece134 n (by omega) hb

private theorem piece136 (n : ℕ) (ha : 1091993≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1123998
  · exact from_row Erdos142Nroot.rowv62462da9c0 (by decide : (1109821819+1)^500≤1091993^749) ha h
  · exact piece135 n (by omega) hb

private theorem piece137 (n : ℕ) (ha : 1088001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1091992
  · exact from_row newvac4a80f0f0 (by decide : (1102486147+1)^500≤1088001^749) ha h
  · exact piece136 n (by omega) hb

private theorem piece138 (n : ℕ) (ha : 1080001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1088000
  · exact from_row newvd187ae9d4b (by decide : (1055327554+1)^500≤1080001^749) ha h
  · exact piece137 n (by omega) hb

private theorem piece139 (n : ℕ) (ha : 1036801≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1080000
  · exact from_row newv39e60b89df (by decide : (1022145870+1)^500≤1036801^749) ha h
  · exact piece138 n (by omega) hb

private theorem piece140 (n : ℕ) (ha : 1014192≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1036800
  · exact from_row newv535a8efe25 (by decide : (992200570+1)^500≤1014192^749) ha h
  · exact piece139 n (by omega) hb

private theorem piece141 (n : ℕ) (ha : 910031≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1014191
  · exact from_row Erdos142Nroot.rowv14deef2def (by decide : (844629090+1)^500≤910031^749) ha h
  · exact piece140 n (by omega) hb

private theorem piece142 (n : ℕ) (ha : 893534≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤910030
  · exact from_row newv35f8f61017 (by decide : (813385508+1)^500≤893534^749) ha h
  · exact piece141 n (by omega) hb

private theorem piece143 (n : ℕ) (ha : 835361≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤893533
  · exact from_row Erdos142Nroot.rowvb32a076a8b (by decide : (742963422+1)^500≤835361^749) ha h
  · exact piece142 n (by omega) hb

private theorem piece144 (n : ℕ) (ha : 824182≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤835360
  · exact from_row newv0ca8aa5ff1 (by decide : (728119079+1)^500≤824182^749) ha h
  · exact piece143 n (by omega) hb

private theorem piece145 (n : ℕ) (ha : 820311≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤824181
  · exact from_row newvd2e89e940b (by decide : (658394372+1)^500≤820311^749) ha h
  · exact piece144 n (by omega) hb

private theorem piece146 (n : ℕ) (ha : 769641≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤820310
  · exact from_row Erdos142Nroot.rowv69f022ad4a (by decide : (657141508+1)^500≤769641^749) ha h
  · exact piece145 n (by omega) hb

private theorem piece147 (n : ℕ) (ha : 755857≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤769640
  · exact from_row newv26fd96d850 (by decide : (614680204+1)^500≤755857^749) ha h
  · exact piece146 n (by omega) hb

private theorem piece148 (n : ℕ) (ha : 733127≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤755856
  · exact from_row Erdos142Nroot.rowv6c30f50162 (by decide : (610995610+1)^500≤733127^749) ha h
  · exact piece147 n (by omega) hb

private theorem piece149 (n : ℕ) (ha : 726377≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤733126
  · exact from_row newvdced5643ae (by decide : (602588262+1)^500≤726377^749) ha h
  · exact piece148 n (by omega) hb

private theorem piece150 (n : ℕ) (ha : 720044≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤726376
  · exact from_row newve42a7c51a3 (by decide : (560059285+1)^500≤720044^749) ha h
  · exact piece149 n (by omega) hb

private theorem piece151 (n : ℕ) (ha : 690509≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤720043
  · exact from_row Erdos142Nroot.rowv3f4fb5f27f (by decide : (558566528+1)^500≤690509^749) ha h
  · exact piece150 n (by omega) hb

private theorem piece152 (n : ℕ) (ha : 678240≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤690508
  · exact from_row newv8ce4cd1181 (by decide : (513004416+1)^500≤678240^749) ha h
  · exact piece151 n (by omega) hb

private theorem piece153 (n : ℕ) (ha : 647515≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤678239
  · exact from_row Erdos142Nroot.rowv33c2108ec1 (by decide : (507284776+1)^500≤647515^749) ha h
  · exact piece152 n (by omega) hb

private theorem piece154 (n : ℕ) (ha : 636065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤647514
  · exact from_row newv11e58c3c16 (by decide : (485228901+1)^500≤636065^749) ha h
  · exact piece153 n (by omega) hb

private theorem piece155 (n : ℕ) (ha : 619039≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤636064
  · exact from_row Erdos142Nroot.rowv550e41f6e2 (by decide : (474234652+1)^500≤619039^749) ha h
  · exact piece154 n (by omega) hb

private theorem piece156 (n : ℕ) (ha : 608129≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤619038
  · exact from_row newv827563217e (by decide : (451780605+1)^500≤608129^749) ha h
  · exact piece155 n (by omega) hb

private theorem piece157 (n : ℕ) (ha : 592465≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤608128
  · exact from_row Erdos142Nroot.rowv51aec49f2a (by decide : (444066596+1)^500≤592465^749) ha h
  · exact piece156 n (by omega) hb

private theorem piece158 (n : ℕ) (ha : 584961≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤592464
  · exact from_row newv38a6e07b0f (by decide : (435668328+1)^500≤584961^749) ha h
  · exact piece157 n (by omega) hb

private theorem piece159 (n : ℕ) (ha : 582057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤584960
  · exact from_row newv92e5cae25b (by decide : (411554204+1)^500≤582057^749) ha h
  · exact piece158 n (by omega) hb

private theorem piece160 (n : ℕ) (ha : 562211≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤582056
  · exact from_row Erdos142Nroot.rowv1de5ab5689 (by decide : (410532985+1)^500≤562211^749) ha h
  · exact piece159 n (by omega) hb

private theorem piece161 (n : ℕ) (ha : 555507≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤562210
  · exact from_row newvca9ed98df9 (by decide : (403222486+1)^500≤555507^749) ha h
  · exact piece160 n (by omega) hb

private theorem piece162 (n : ℕ) (ha : 553529≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤555506
  · exact from_row newvc126024736 (by decide : (401073318+1)^500≤553529^749) ha h
  · exact piece161 n (by omega) hb

private theorem piece163 (n : ℕ) (ha : 553339≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤553528
  · exact from_row newv2546214a20 (by decide : (400867245+1)^500≤553339^749) ha h
  · exact piece162 n (by omega) hb

private theorem piece164 (n : ℕ) (ha : 553331≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤553338
  · exact from_row newvef097f9c66 (by decide : (400858782+1)^500≤553331^749) ha h
  · exact piece163 n (by omega) hb

private theorem piece165 (n : ℕ) (ha : 552775≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤553330
  · exact from_row newv4e44640445 (by decide : (400255661+1)^500≤552775^749) ha h
  · exact piece164 n (by omega) hb

private theorem piece166 (n : ℕ) (ha : 552373≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤552774
  · exact from_row newv521ca25ab4 (by decide : (390082518+1)^500≤552373^749) ha h
  · exact piece165 n (by omega) hb

private theorem piece167 (n : ℕ) (ha : 543321≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤552372
  · exact from_row Erdos142Nroot.rowvfb6ce51719 (by decide : (390044047+1)^500≤543321^749) ha h
  · exact piece166 n (by omega) hb

private theorem piece168 (n : ℕ) (ha : 533838≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤543320
  · exact from_row newv0a7675774c (by decide : (373951710+1)^500≤533838^749) ha h
  · exact piece167 n (by omega) hb

private theorem piece169 (n : ℕ) (ha : 515607≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤533837
  · exact from_row Erdos142Nroot.rowva89684eb8e (by decide : (360622741+1)^500≤515607^749) ha h
  · exact piece168 n (by omega) hb

private theorem piece170 (n : ℕ) (ha : 507271≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤515606
  · exact from_row newvab76b22ffe (by decide : (351924128+1)^500≤507271^749) ha h
  · exact piece169 n (by omega) hb

private theorem piece171 (n : ℕ) (ha : 506644≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤507270
  · exact from_row newv7f2844149c (by decide : (285031033+1)^500≤506644^749) ha h
  · exact piece170 n (by omega) hb

private theorem piece172 (n : ℕ) (ha : 440087≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤506643
  · exact from_row Erdos142Nroot.rowvf318328812 (by decide : (284459453+1)^500≤440087^749) ha h
  · exact piece171 n (by omega) hb

private theorem piece173 (n : ℕ) (ha : 432528≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤440086
  · exact from_row newv18d40efc89 (by decide : (263251462+1)^500≤432528^749) ha h
  · exact piece172 n (by omega) hb

private theorem piece174 (n : ℕ) (ha : 414625≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤432527
  · exact from_row Erdos142Nroot.rowv0196279168 (by decide : (260164318+1)^500≤414625^749) ha h
  · exact piece173 n (by omega) hb

private theorem piece175 (n : ℕ) (ha : 408719≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤414624
  · exact from_row newvffe2664f64 (by decide : (254632782+1)^500≤408719^749) ha h
  · exact piece174 n (by omega) hb

private theorem piece176 (n : ℕ) (ha : 407536≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤408718
  · exact from_row newv67fc65d42e (by decide : (240434619+1)^500≤407536^749) ha h
  · exact piece175 n (by omega) hb

private theorem piece177 (n : ℕ) (ha : 392798≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤407535
  · exact from_row Erdos142Nroot.rowv15e6162d34 (by decide : (239918853+1)^500≤392798^749) ha h
  · exact piece176 n (by omega) hb

private theorem piece178 (n : ℕ) (ha : 386109≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤392797
  · exact from_row newv733061f3d6 (by decide : (207766811+1)^500≤386109^749) ha h
  · exact piece177 n (by omega) hb

private theorem piece179 (n : ℕ) (ha : 354640≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤386108
  · exact from_row Erdos142Nroot.rowv4d6d9d1e1b (by decide : (205864305+1)^500≤354640^749) ha h
  · exact piece178 n (by omega) hb

private theorem piece180 (n : ℕ) (ha : 348649≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤354639
  · exact from_row newv6e17b6fbd8 (by decide : (186599524+1)^500≤348649^749) ha h
  · exact piece179 n (by omega) hb

private theorem piece181 (n : ℕ) (ha : 329988≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤348648
  · exact from_row Erdos142Nroot.rowve117300436 (by decide : (184803045+1)^500≤329988^749) ha h
  · exact piece180 n (by omega) hb

private theorem piece182 (n : ℕ) (ha : 324444≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤329987
  · exact from_row newv52337b1760 (by decide : (176140648+1)^500≤324444^749) ha h
  · exact piece181 n (by omega) hb

private theorem piece183 (n : ℕ) (ha : 316771≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤324443
  · exact from_row Erdos142Nroot.rowv48d20af105 (by decide : (173826678+1)^500≤316771^749) ha h
  · exact piece182 n (by omega) hb

private theorem piece184 (n : ℕ) (ha : 312267≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤316770
  · exact from_row newv35d8e81fa1 (by decide : (170136761+1)^500≤312267^749) ha h
  · exact piece183 n (by omega) hb

private theorem piece185 (n : ℕ) (ha : 311467≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤312266
  · exact from_row newv6b681bc529 (by decide : (167015868+1)^500≤311467^749) ha h
  · exact piece184 n (by omega) hb

private theorem piece186 (n : ℕ) (ha : 308395≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤311466
  · exact from_row Erdos142Nroot.rowvd03080c416 (by decide : (166986718+1)^500≤308395^749) ha h
  · exact piece185 n (by omega) hb

private theorem piece187 (n : ℕ) (ha : 303242≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤308394
  · exact from_row newv25f3568b44 (by decide : (153565118+1)^500≤303242^749) ha h
  · exact piece186 n (by omega) hb

private theorem piece188 (n : ℕ) (ha : 290271≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤303241
  · exact from_row Erdos142Nroot.rowvc94bf48ce2 (by decide : (152503175+1)^500≤290271^749) ha h
  · exact piece187 n (by omega) hb

private theorem piece189 (n : ℕ) (ha : 285443≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤290270
  · exact from_row newv766dc9b1a6 (by decide : (141328064+1)^500≤285443^749) ha h
  · exact piece188 n (by omega) hb

private theorem piece190 (n : ℕ) (ha : 273768≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤285442
  · exact from_row Erdos142Nroot.rowv0bae77d6e9 (by decide : (139700551+1)^500≤273768^749) ha h
  · exact piece189 n (by omega) hb

private theorem piece191 (n : ℕ) (ha : 269236≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤273767
  · exact from_row newvc8e1d86a13 (by decide : (129913353+1)^500≤269236^749) ha h
  · exact piece190 n (by omega) hb

private theorem piece192 (n : ℕ) (ha : 260227≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤269235
  · exact from_row Erdos142Nroot.rowv0622220057 (by decide : (129477849+1)^500≤260227^749) ha h
  · exact piece191 n (by omega) hb

private theorem piece193 (n : ℕ) (ha : 255936≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤260226
  · exact from_row newv09016aa3bf (by decide : (123074443+1)^500≤255936^749) ha h
  · exact piece192 n (by omega) hb

private theorem piece194 (n : ℕ) (ha : 217056≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤255935
  · exact from_row Erdos142Nroot.rowva5a9fa6329 (by decide : (98669778+1)^500≤217056^749) ha h
  · exact piece193 n (by omega) hb

private theorem piece195 (n : ℕ) (ha : 213529≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤217055
  · exact from_row newvaf1c0e6472 (by decide : (87758878+1)^500≤213529^749) ha h
  · exact piece194 n (by omega) hb

private theorem piece196 (n : ℕ) (ha : 199783≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤213528
  · exact from_row Erdos142Nroot.rowvdfde050593 (by decide : (87143395+1)^500≤199783^749) ha h
  · exact piece195 n (by omega) hb

private theorem piece197 (n : ℕ) (ha : 196558≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤199782
  · exact from_row newv244835ef15 (by decide : (72270923+1)^500≤196558^749) ha h
  · exact piece196 n (by omega) hb

private theorem piece198 (n : ℕ) (ha : 174093≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤196557
  · exact from_row Erdos142Nroot.rowvf906c40bf1 (by decide : (70907011+1)^500≤174093^749) ha h
  · exact piece197 n (by omega) hb

private theorem piece199 (n : ℕ) (ha : 171314≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤174092
  · exact from_row newv722a58a3c6 (by decide : (62965143+1)^500≤171314^749) ha h
  · exact piece198 n (by omega) hb

private theorem piece200 (n : ℕ) (ha : 157636≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤171313
  · exact from_row Erdos142Nroot.rowv9d5f4bf4e2 (by decide : (61105989+1)^500≤157636^749) ha h
  · exact piece199 n (by omega) hb

private theorem piece201 (n : ℕ) (ha : 155140≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤157635
  · exact from_row newv873a6a46d8 (by decide : (57426228+1)^500≤155140^749) ha h
  · exact piece200 n (by omega) hb

private theorem piece202 (n : ℕ) (ha : 148075≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤155139
  · exact from_row Erdos142Nroot.rowvef0b18249b (by decide : (55639185+1)^500≤148075^749) ha h
  · exact piece201 n (by omega) hb

private theorem piece203 (n : ℕ) (ha : 145743≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤148074
  · exact from_row newv9469221ef1 (by decide : (51073993+1)^500≤145743^749) ha h
  · exact piece202 n (by omega) hb

private theorem piece204 (n : ℕ) (ha : 138517≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤145742
  · exact from_row Erdos142Nroot.rowv9742219369 (by decide : (50346273+1)^500≤138517^749) ha h
  · exact piece203 n (by omega) hb

private theorem piece205 (n : ℕ) (ha : 136347≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤138516
  · exact from_row newv7fd77ea98d (by decide : (47369821+1)^500≤136347^749) ha h
  · exact piece204 n (by omega) hb

private theorem piece206 (n : ℕ) (ha : 125353≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤136346
  · exact from_row Erdos142Nroot.rowv7a80f99966 (by decide : (43351188+1)^500≤125353^749) ha h
  · exact piece205 n (by omega) hb

private theorem piece207 (n : ℕ) (ha : 123406≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤125352
  · exact from_row newv7031255880 (by decide : (35860697+1)^500≤123406^749) ha h
  · exact piece206 n (by omega) hb

private theorem piece208 (n : ℕ) (ha : 109641≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤123405
  · exact from_row Erdos142Nroot.rowvaf5f00e3f0 (by decide : (35471436+1)^500≤109641^749) ha h
  · exact piece207 n (by omega) hb

private theorem piece209 (n : ℕ) (ha : 107958≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤109640
  · exact from_row newv3956971853 (by decide : (30806254+1)^500≤107958^749) ha h
  · exact piece208 n (by omega) hb

private theorem piece210 (n : ℕ) (ha : 98857≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤107957
  · exact from_row Erdos142Nroot.rowvce81527f7d (by decide : (30375311+1)^500≤98857^749) ha h
  · exact piece209 n (by omega) hb

private theorem piece211 (n : ℕ) (ha : 97353≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤98856
  · exact from_row newv1758467321 (by decide : (25752985+1)^500≤97353^749) ha h
  · exact piece210 n (by omega) hb

private theorem piece212 (n : ℕ) (ha : 86987≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤97352
  · exact from_row Erdos142Nroot.rowvf455b03fce (by decide : (25078222+1)^500≤86987^749) ha h
  · exact piece211 n (by omega) hb

private theorem piece213 (n : ℕ) (ha : 85678≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤86986
  · exact from_row newv4d56179587 (by decide : (22248443+1)^500≤85678^749) ha h
  · exact piece212 n (by omega) hb

private theorem piece214 (n : ℕ) (ha : 78687≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤85677
  · exact from_row Erdos142Nroot.rowva3fcaa830d (by decide : (21580261+1)^500≤78687^749) ha h
  · exact piece213 n (by omega) hb

private theorem piece215 (n : ℕ) (ha : 77513≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤78686
  · exact from_row newv33fb300ebc (by decide : (19592387+1)^500≤77513^749) ha h
  · exact piece214 n (by omega) hb

private theorem piece216 (n : ℕ) (ha : 72669≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤77512
  · exact from_row Erdos142Nroot.rowv8075caf8ce (by decide : (19155822+1)^500≤72669^749) ha h
  · exact piece215 n (by omega) hb

private theorem piece217 (n : ℕ) (ha : 71593≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤72668
  · exact from_row newvaea64d0bf0 (by decide : (17566305+1)^500≤71593^749) ha h
  · exact piece216 n (by omega) hb

private theorem piece218 (n : ℕ) (ha : 67439≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤71592
  · exact from_row Erdos142Nroot.rowvc5faee36e5 (by decide : (17127972+1)^500≤67439^749) ha h
  · exact piece217 n (by omega) hb

private theorem piece219 (n : ℕ) (ha : 66447≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤67438
  · exact from_row newv8e144bd5de (by decide : (14541417+1)^500≤66447^749) ha h
  · exact piece218 n (by omega) hb

private theorem piece220 (n : ℕ) (ha : 60094≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤66446
  · exact from_row Erdos142Nroot.rowv4ef717ee2b (by decide : (14410621+1)^500≤60094^749) ha h
  · exact piece219 n (by omega) hb

private theorem piece221 (n : ℕ) (ha : 59219≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤60093
  · exact from_row newv6ae326d235 (by decide : (12430047+1)^500≤59219^749) ha h
  · exact piece220 n (by omega) hb

private theorem piece222 (n : ℕ) (ha : 54366≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59218
  · exact from_row Erdos142Nroot.rowv8a77256c7f (by decide : (12402582+1)^500≤54366^749) ha h
  · exact piece221 n (by omega) hb

private theorem piece223 (n : ℕ) (ha : 53581≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤54365
  · exact from_row newv0202ce09c9 (by decide : (10946111+1)^500≤53581^749) ha h
  · exact piece222 n (by omega) hb

private theorem piece224 (n : ℕ) (ha : 49414≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤53580
  · exact from_row Erdos142Nroot.rowvb0ed21604d (by decide : (10749253+1)^500≤49414^749) ha h
  · exact piece223 n (by omega) hb

private theorem piece225 (n : ℕ) (ha : 48707≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤49413
  · exact from_row newv4ae7e84dd0 (by decide : (9124822+1)^500≤48707^749) ha h
  · exact piece224 n (by omega) hb

private theorem piece226 (n : ℕ) (ha : 44206≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤48706
  · exact from_row Erdos142Nroot.rowvc0a15e0a60 (by decide : (9097668+1)^500≤44206^749) ha h
  · exact piece225 n (by omega) hb

private theorem piece227 (n : ℕ) (ha : 43580≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤44205
  · exact from_row newv1fe364d893 (by decide : (7821836+1)^500≤43580^749) ha h
  · exact piece226 n (by omega) hb

private theorem piece228 (n : ℕ) (ha : 39888≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤43579
  · exact from_row Erdos142Nroot.rowv5c6362f5fb (by decide : (7799360+1)^500≤39888^749) ha h
  · exact piece227 n (by omega) hb

private theorem piece229 (n : ℕ) (ha : 39329≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤39887
  · exact from_row newv4214699bca (by decide : (6757043+1)^500≤39329^749) ha h
  · exact piece228 n (by omega) hb

private theorem piece230 (n : ℕ) (ha : 36177≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤39328
  · exact from_row Erdos142Nroot.rowve635133111 (by decide : (6737795+1)^500≤36177^749) ha h
  · exact piece229 n (by omega) hb

private theorem piece231 (n : ℕ) (ha : 35674≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤36176
  · exact from_row newva8378e73cd (by decide : (6083335+1)^500≤35674^749) ha h
  · exact piece230 n (by omega) hb

private theorem piece232 (n : ℕ) (ha : 33713≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤35673
  · exact from_row Erdos142Nroot.rowv9f84145928 (by decide : (6062264+1)^500≤33713^749) ha h
  · exact piece231 n (by omega) hb

private theorem piece233 (n : ℕ) (ha : 33248≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤33712
  · exact from_row newv91ec641127 (by decide : (5001335+1)^500≤33248^749) ha h
  · exact piece232 n (by omega) hb

private theorem piece234 (n : ℕ) (ha : 29385≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤33247
  · exact from_row Erdos142Nroot.rowv868702953a (by decide : (4934520+1)^500≤29385^749) ha h
  · exact piece233 n (by omega) hb

private theorem piece235 (n : ℕ) (ha : 28985≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤29384
  · exact from_row newvf9ccdd7add (by decide : (4325307+1)^500≤28985^749) ha h
  · exact piece234 n (by omega) hb

private theorem piece236 (n : ℕ) (ha : 26863≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤28984
  · exact from_row Erdos142Nroot.rowv579a276fc4 (by decide : (4313757+1)^500≤26863^749) ha h
  · exact piece235 n (by omega) hb

private theorem piece237 (n : ℕ) (ha : 26500≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26862
  · exact from_row newv1feada3a66 (by decide : (3715002+1)^500≤26500^749) ha h
  · exact piece236 n (by omega) hb

private theorem piece238 (n : ℕ) (ha : 24010≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26499
  · exact from_row Erdos142Nroot.rowv8e51a1eebe (by decide : (3646038+1)^500≤24010^749) ha h
  · exact piece237 n (by omega) hb

private theorem piece239 (n : ℕ) (ha : 23690≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤24009
  · exact from_row newvb2784751ba (by decide : (3025030+1)^500≤23690^749) ha h
  · exact piece238 n (by omega) hb

private theorem piece240 (n : ℕ) (ha : 21054≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23689
  · exact from_row Erdos142Nroot.rowv037a5a96aa (by decide : (2994505+1)^500≤21054^749) ha h
  · exact piece239 n (by omega) hb

private theorem piece241 (n : ℕ) (ha : 20776≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤21053
  · exact from_row newv738f81d047 (by decide : (2651872+1)^500≤20776^749) ha h
  · exact piece240 n (by omega) hb

private theorem piece242 (n : ℕ) (ha : 18165≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20775
  · exact from_row Erdos142Nroot.rowv6baa8c8571 (by decide : (2400528+1)^500≤18165^749) ha h
  · exact piece241 n (by omega) hb

private theorem piece243 (n : ℕ) (ha : 17929≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18164
  · exact from_row newvababdab8f2 (by decide : (2037755+1)^500≤17929^749) ha h
  · exact piece242 n (by omega) hb

private theorem piece244 (n : ℕ) (ha : 16237≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17928
  · exact from_row Erdos142Nroot.rowv2803bdcf6f (by decide : (2029245+1)^500≤16237^749) ha h
  · exact piece243 n (by omega) hb

private theorem piece245 (n : ℕ) (ha : 16029≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16236
  · exact from_row newv92c1650b40 (by decide : (1773723+1)^500≤16029^749) ha h
  · exact piece244 n (by omega) hb

private theorem piece246 (n : ℕ) (ha : 14752≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16028
  · exact from_row Erdos142Nroot.rowvfc476f9702 (by decide : (1757655+1)^500≤14752^749) ha h
  · exact piece245 n (by omega) hb

private theorem piece247 (n : ℕ) (ha : 14565≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14751
  · exact from_row newv0b2fd97767 (by decide : (1583552+1)^500≤14565^749) ha h
  · exact piece246 n (by omega) hb

private theorem piece248 (n : ℕ) (ha : 13231≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14564
  · exact from_row Erdos142Nroot.rowva49eaf90c9 (by decide : (1493280+1)^500≤13231^749) ha h
  · exact piece247 n (by omega) hb

private theorem piece249 (n : ℕ) (ha : 13065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13230
  · exact from_row newvd5836444bb (by decide : (1305991+1)^500≤13065^749) ha h
  · exact piece248 n (by omega) hb

private theorem piece250 (n : ℕ) (ha : 11992≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13064
  · exact from_row Erdos142Nroot.rowvc53e58b73b (by decide : (1288691+1)^500≤11992^749) ha h
  · exact piece249 n (by omega) hb

private theorem piece251 (n : ℕ) (ha : 11843≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11991
  · exact from_row newvb4aa84329d (by decide : (1008015+1)^500≤11843^749) ha h
  · exact piece250 n (by omega) hb

private theorem piece252 (n : ℕ) (ha : 10153≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11842
  · exact from_row Erdos142Nroot.rowve34f1ece85 (by decide : (1004301+1)^500≤10153^749) ha h
  · exact piece251 n (by omega) hb

private theorem piece253 (n : ℕ) (ha : 10029≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10152
  · exact from_row newvb8507c9f8d (by decide : (869972+1)^500≤10029^749) ha h
  · exact piece252 n (by omega) hb

private theorem piece254 (n : ℕ) (ha : 8762≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10028
  · exact from_row Erdos142Nroot.rowvd8f4843473 (by decide : (805330+1)^500≤8762^749) ha h
  · exact piece253 n (by omega) hb

private theorem piece255 (n : ℕ) (ha : 8656≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8761
  · exact from_row newvecb1fe5611 (by decide : (675125+1)^500≤8656^749) ha h
  · exact piece254 n (by omega) hb

private theorem piece256 (n : ℕ) (ha : 7760≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8655
  · exact from_row Erdos142Nroot.rowv9c80db4208 (by decide : (671328+1)^500≤7760^749) ha h
  · exact piece255 n (by omega) hb

private theorem piece257 (n : ℕ) (ha : 7667≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7759
  · exact from_row newveb7b09af26 (by decide : (591484+1)^500≤7667^749) ha h
  · exact piece256 n (by omega) hb

private theorem piece258 (n : ℕ) (ha : 6847≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7666
  · exact from_row Erdos142Nroot.rowv8034244e84 (by decide : (556538+1)^500≤6847^749) ha h
  · exact piece257 n (by omega) hb

private theorem piece259 (n : ℕ) (ha : 6766≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6846
  · exact from_row newv14e89f7d05 (by decide : (472663+1)^500≤6766^749) ha h
  · exact piece258 n (by omega) hb

private theorem piece260 (n : ℕ) (ha : 6128≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6765
  · exact from_row Erdos142Nroot.rowv1f79f191cd (by decide : (471392+1)^500≤6128^749) ha h
  · exact piece259 n (by omega) hb

private theorem piece261 (n : ℕ) (ha : 6057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6127
  · exact from_row newved79ae383d (by decide : (348718+1)^500≤6057^749) ha h
  · exact piece260 n (by omega) hb

private theorem piece262 (n : ℕ) (ha : 4956≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6056
  · exact from_row Erdos142Nroot.rowv572e592932 (by decide : (342985+1)^500≤4956^749) ha h
  · exact piece261 n (by omega) hb

private theorem piece263 (n : ℕ) (ha : 4900≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4955
  · exact from_row newvdb0a341dba (by decide : (260328+1)^500≤4900^749) ha h
  · exact piece262 n (by omega) hb

private theorem piece264 (n : ℕ) (ha : 4096≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4899
  · exact from_row Erdos142Nroot.rowv81cef8ee90 (by decide : (257760+1)^500≤4096^749) ha h
  · exact piece263 n (by omega) hb

private theorem piece265 (n : ℕ) (ha : 4051≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4095
  · exact from_row newv98af8e4c03 (by decide : (215103+1)^500≤4051^749) ha h
  · exact piece264 n (by omega) hb

private theorem piece266 (n : ℕ) (ha : 3583≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4050
  · exact from_row Erdos142Nroot.rowvb1c6fff41d (by decide : (210961+1)^500≤3583^749) ha h
  · exact piece265 n (by omega) hb

private theorem piece267 (n : ℕ) (ha : 3544≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3582
  · exact from_row newvb2bb2c2ac4 (by decide : (181461+1)^500≤3544^749) ha h
  · exact piece266 n (by omega) hb

private theorem piece268 (n : ℕ) (ha : 3235≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3543
  · exact from_row Erdos142Nroot.rowvdb02ebe176 (by decide : (181020+1)^500≤3235^749) ha h
  · exact piece267 n (by omega) hb

private theorem piece269 (n : ℕ) (ha : 3201≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3234
  · exact from_row newv54241f4e17 (by decide : (150868+1)^500≤3201^749) ha h
  · exact piece268 n (by omega) hb

private theorem piece270 (n : ℕ) (ha : 2619≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3200
  · exact from_row Erdos142Nroot.rowve40fbf654c (by decide : (131929+1)^500≤2619^749) ha h
  · exact piece269 n (by omega) hb

private theorem piece271 (n : ℕ) (ha : 2592≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2618
  · exact from_row newv416670b56c (by decide : (107332+1)^500≤2592^749) ha h
  · exact piece270 n (by omega) hb

private theorem piece272 (n : ℕ) (ha : 2252≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2591
  · exact from_row Erdos142Nroot.rowvae24ab7c55 (by decide : (105190+1)^500≤2252^749) ha h
  · exact piece271 n (by omega) hb

private theorem piece273 (n : ℕ) (ha : 2229≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2251
  · exact from_row newve0f6decaf7 (by decide : (86388+1)^500≤2229^749) ha h
  · exact piece272 n (by omega) hb

private theorem piece274 (n : ℕ) (ha : 1908≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2228
  · exact from_row Erdos142Nroot.rowvd2145784b4 (by decide : (82080+1)^500≤1908^749) ha h
  · exact piece273 n (by omega) hb

private theorem piece275 (n : ℕ) (ha : 1889≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1907
  · exact from_row newvbac8965159 (by decide : (67223+1)^500≤1889^749) ha h
  · exact piece274 n (by omega) hb

private theorem piece276 (n : ℕ) (ha : 1666≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1888
  · exact from_row Erdos142Nroot.rowvfa197a3398 (by decide : (66990+1)^500≤1666^749) ha h
  · exact piece275 n (by omega) hb

private theorem piece277 (n : ℕ) (ha : 1650≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1665
  · exact from_row newve1c93a959d (by decide : (52690+1)^500≤1650^749) ha h
  · exact piece276 n (by omega) hb

private theorem piece278 (n : ℕ) (ha : 1416≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1649
  · exact from_row Erdos142Nroot.rowva2a3744313 (by decide : (52488+1)^500≤1416^749) ha h
  · exact piece277 n (by omega) hb

private theorem piece279 (n : ℕ) (ha : 1402≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1415
  · exact from_row newv0fc250942e (by decide : (42953+1)^500≤1402^749) ha h
  · exact piece278 n (by omega) hb

private theorem piece280 (n : ℕ) (ha : 1238≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1401
  · exact from_row Erdos142Nroot.rowvfe48d14e42 (by decide : (42900+1)^500≤1238^749) ha h
  · exact piece279 n (by omega) hb

private theorem piece281 (n : ℕ) (ha : 1226≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1237
  · exact from_row newvb9df896bfe (by decide : (33186+1)^500≤1226^749) ha h
  · exact piece280 n (by omega) hb

private theorem piece282 (n : ℕ) (ha : 1041≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1225
  · exact from_row Erdos142Nroot.rowva83a7a7778 (by decide : (33117+1)^500≤1041^749) ha h
  · exact piece281 n (by omega) hb

private theorem piece283 (n : ℕ) (ha : 1032≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1040
  · exact from_row Erdos142Nroot.rowv0e23b0232b (by decide : (26054+1)^500≤1032^749) ha h
  · exact piece282 n (by omega) hb

private theorem piece284 (n : ℕ) (ha : 886≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1031
  · exact from_row Erdos142Nroot.rowvcf9f004b38 (by decide : (25990+1)^500≤886^749) ha h
  · exact piece283 n (by omega) hb

private theorem piece285 (n : ℕ) (ha : 878≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤885
  · exact from_row newva83f390e8b (by decide : (22009+1)^500≤878^749) ha h
  · exact piece284 n (by omega) hb

private theorem piece286 (n : ℕ) (ha : 750≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤877
  · exact from_row Erdos142Nroot.rowv0bf040b83e (by decide : (20261+1)^500≤750^749) ha h
  · exact piece285 n (by omega) hb

private theorem piece287 (n : ℕ) (ha : 744≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤749
  · exact from_row newv5a8e87345d (by decide : (15807+1)^500≤744^749) ha h
  · exact piece286 n (by omega) hb

private theorem piece288 (n : ℕ) (ha : 635≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤743
  · exact from_row Erdos142Nroot.rowv34e5366707 (by decide : (15775+1)^500≤635^749) ha h
  · exact piece287 n (by omega) hb

private theorem piece289 (n : ℕ) (ha : 630≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤634
  · exact from_row Erdos142Nroot.rowv8ae01ceaf8 (by decide : (11168+1)^500≤630^749) ha h
  · exact piece288 n (by omega) hb

private theorem piece290 (n : ℕ) (ha : 503≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤629
  · exact from_row Erdos142Nroot.rowvb380df417d (by decide : (11132+1)^500≤503^749) ha h
  · exact piece289 n (by omega) hb

private theorem piece291 (n : ℕ) (ha : 499≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤502
  · exact from_row newv62b0f5ed09 (by decide : (8623+1)^500≤499^749) ha h
  · exact piece290 n (by omega) hb

private theorem piece292 (n : ℕ) (ha : 411≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤498
  · exact from_row Erdos142Nroot.rowv35c02858ab (by decide : (8209+1)^500≤411^749) ha h
  · exact piece291 n (by omega) hb

private theorem piece293 (n : ℕ) (ha : 407≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤410
  · exact from_row newv5e901c2708 (by decide : (6911+1)^500≤407^749) ha h
  · exact piece292 n (by omega) hb

private theorem piece294 (n : ℕ) (ha : 365≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤406
  · exact from_row Erdos142Nroot.rowvdccf5cf44a (by decide : (6887+1)^500≤365^749) ha h
  · exact piece293 n (by omega) hb

private theorem piece295 (n : ℕ) (ha : 363≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤364
  · exact from_row Erdos142Nroot.rowv2a4df881dd (by decide : (5428+1)^500≤363^749) ha h
  · exact piece294 n (by omega) hb

private theorem piece296 (n : ℕ) (ha : 311≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤362
  · exact from_row Erdos142Nroot.rowva35e6362d2 (by decide : (5418+1)^500≤311^749) ha h
  · exact piece295 n (by omega) hb

private theorem piece297 (n : ℕ) (ha : 242≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤310
  · exact from_row newv74b3edbce7 (by decide : (3708+1)^500≤242^749) ha h
  · exact piece296 n (by omega) hb

private theorem piece298 (n : ℕ) (ha : 240≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤241
  · exact from_row newv2b4bf5d330 (by decide : (2716+1)^500≤240^749) ha h
  · exact piece297 n (by omega) hb

private theorem piece299 (n : ℕ) (ha : 196≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤239
  · exact from_row Erdos142Nroot.rowv7cc57f0d51 (by decide : (2708+1)^500≤196^749) ha h
  · exact piece298 n (by omega) hb

private theorem piece300 (n : ℕ) (ha : 195≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤195
  · exact from_row newvdd8da2f3e8 (by decide : (2223+1)^500≤195^749) ha h
  · exact piece299 n (by omega) hb

private theorem piece301 (n : ℕ) (ha : 171≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤194
  · exact from_row Erdos142Nroot.rowv10a7cb594e (by decide : (2206+1)^500≤171^749) ha h
  · exact piece300 n (by omega) hb

private theorem piece302 (n : ℕ) (ha : 170≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤170
  · exact from_row newv89565fab33 (by decide : (1786+1)^500≤170^749) ha h
  · exact piece301 n (by omega) hb

private theorem piece303 (n : ℕ) (ha : 148≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤169
  · exact from_row Erdos142Nroot.rowv0c0175c6fd (by decide : (1776+1)^500≤148^749) ha h
  · exact piece302 n (by omega) hb

private theorem piece304 (n : ℕ) (ha : 147≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤147
  · exact from_row seed147 (by decide : (1223+1)^500≤147^749) ha h
  · exact piece303 n (by omega) hb

private theorem piece305 (n : ℕ) (ha : 115≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤146
  · exact from_row seed146 (by decide : (1218+1)^500≤115^749) ha h
  · exact piece304 n (by omega) hb

private theorem piece306 (n : ℕ) (ha : 92≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤114
  · exact from_row seed114 (by decide : (863+1)^500≤92^749) ha h
  · exact piece305 n (by omega) hb

private theorem piece307 (n : ℕ) (ha : 77≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤91
  · exact from_row seed91 (by decide : (668+1)^500≤77^749) ha h
  · exact piece306 n (by omega) hb

private theorem piece308 (n : ℕ) (ha : 60≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤76
  · exact from_row seed76 (by decide : (456+1)^500≤60^749) ha h
  · exact piece307 n (by omega) hb

private theorem piece309 (n : ℕ) (ha : 48≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59
  · exact from_row seed59 (by decide : (323+1)^500≤48^749) ha h
  · exact piece308 n (by omega) hb

private theorem piece310 (n : ℕ) (ha : 39≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤47
  · exact from_row seed47 (by decide : (238+1)^500≤39^749) ha h
  · exact piece309 n (by omega) hb

private theorem piece311 (n : ℕ) (ha : 31≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤38
  · exact from_row seed38 (by decide : (164+1)^500≤31^749) ha h
  · exact piece310 n (by omega) hb

private theorem piece312 (n : ℕ) (ha : 24≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤30
  · exact from_row seed30 (by decide : (113+1)^500≤24^749) ha h
  · exact piece311 n (by omega) hb

private theorem piece313 (n : ℕ) (ha : 19≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23
  · exact from_row seed23 (by decide : (81+1)^500≤19^749) ha h
  · exact piece312 n (by omega) hb

private theorem piece314 (n : ℕ) (ha : 15≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18
  · exact from_row seed18 (by decide : (53+1)^500≤15^749) ha h
  · exact piece313 n (by omega) hb

private theorem piece315 (n : ℕ) (ha : 11≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14
  · exact from_row seed14 (by decide : (35+1)^500≤11^749) ha h
  · exact piece314 n (by omega) hb

private theorem piece316 (n : ℕ) (ha : 9≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10
  · exact from_row seed10 (by decide : (23+1)^500≤9^749) ha h
  · exact piece315 n (by omega) hb

private theorem piece317 (n : ℕ) (ha : 6≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8
  · exact from_row seed8 (by decide : (13+1)^500≤6^749) ha h
  · exact piece316 n (by omega) hb

private theorem piece318 (n : ℕ) (ha : 5≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5
  · exact from_row seed5 (by decide : (8+1)^500≤5^749) ha h
  · exact piece317 n (by omega) hb

private theorem piece319 (n : ℕ) (ha : 3≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4
  · exact from_row seed4 (by decide : (4+1)^500≤3^749) ha h
  · exact piece318 n (by omega) hb

private theorem piece320 (n : ℕ) (ha : 2≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2
  · exact from_row seed2 (by decide : (1+1)^500≤2^749) ha h
  · exact piece319 n (by omega) hb

private theorem piece321 (n : ℕ) (ha : 1≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1
  · exact from_row seed1 (by decide : (0+1)^500≤1^749) ha h
  · exact piece320 n (by omega) hb

theorem finite_bound (n : ℕ) (hn : 1≤n) (hi : n≤2409308504186880) : Bound n := piece321 n hn hi
end Erdos142Graded
