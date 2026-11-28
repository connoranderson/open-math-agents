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
import RefSphere14

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
def Bound (n : ℕ) : Prop := ∃ w, Pack n w ∧ (w+1)^432≤n^647

private theorem from_row {n k w a : ℕ} (row : Pack k w) (h : (w+1)^432≤a^647) (lo : a≤n) (hi : n≤k) : Bound n :=
  ⟨w,pack_shrink row hi,h.trans (Nat.pow_le_pow_left lo 647)⟩

private theorem piece1 (n : ℕ) (ha : 1725641124093953≤n) (hb : n≤3129004479000576) : Bound n := by
  exact from_row capvf0f8398ab7 (by decide : (64162949396725463867187+1)^432≤1725641124093953^647) ha (by omega)

private theorem piece2 (n : ℕ) (ha : 103178680393729≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1725641124093952
  · exact from_row capv1e2c48217c (by decide : (859132062141145392621+1)^432≤103178680393729^647) ha h
  · exact piece1 n (by omega) hb

private theorem piece3 (n : ℕ) (ha : 9938421977089≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤103178680393728
  · exact from_row capvd5a6d68c17 (by decide : (28550681404757148437+1)^432≤9938421977089^647) ha h
  · exact piece2 n (by omega) hb

private theorem piece4 (n : ℕ) (ha : 1378043678721≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤9938421977088
  · exact from_row capv8fba4b568f (by decide : (1496511939282226562+1)^432≤1378043678721^647) ha h
  · exact piece3 n (by omega) hb

private theorem piece5 (n : ℕ) (ha : 265887275009≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1378043678720
  · exact from_row capv16ed0c5888 (by decide : (127846121209739887+1)^432≤265887275009^647) ha h
  · exact piece4 n (by omega) hb

private theorem piece6 (n : ℕ) (ha : 67169169409≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤265887275008
  · exact from_row capv475c99058b (by decide : (16194268573410987+1)^432≤67169169409^647) ha h
  · exact piece5 n (by omega) hb

private theorem piece7 (n : ℕ) (ha : 21159268353≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤67169169408
  · exact from_row capvbd5e0d86dd (by decide : (2779530283277761+1)^432≤21159268353^647) ha h
  · exact piece6 n (by omega) hb

private theorem piece8 (n : ℕ) (ha : 8375777281≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤21159268352
  · exact from_row capvafb6f00549 (by decide : (656520145103263+1)^432≤8375777281^647) ha h
  · exact piece7 n (by omega) hb

private theorem piece9 (n : ℕ) (ha : 3732156417≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤8375777280
  · exact from_row capv2f2cfe6818 (by decide : (205398512593978+1)^432≤3732156417^647) ha h
  · exact piece8 n (by omega) hb

private theorem piece10 (n : ℕ) (ha : 1836051457≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3732156416
  · exact from_row capv1b97f1df8c (by decide : (70507261964711+1)^432≤1836051457^647) ha h
  · exact piece9 n (by omega) hb

private theorem piece11 (n : ℕ) (ha : 1075094529≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1836051456
  · exact from_row capvb1de1bebcc (by decide : (28544354134924+1)^432≤1075094529^647) ha h
  · exact piece10 n (by omega) hb

private theorem piece12 (n : ℕ) (ha : 618164225≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1075094528
  · exact from_row capveb8ed95e76 (by decide : (14135132843220+1)^432≤618164225^647) ha h
  · exact piece11 n (by omega) hb

private theorem piece13 (n : ℕ) (ha : 388836353≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤618164224
  · exact from_row capv57f08931f8 (by decide : (6939026367187+1)^432≤388836353^647) ha h
  · exact piece12 n (by omega) hb

private theorem piece14 (n : ℕ) (ha : 267024385≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤388836352
  · exact from_row capv9c736e0134 (by decide : (3710908524458+1)^432≤267024385^647) ha h
  · exact piece13 n (by omega) hb

private theorem piece15 (n : ℕ) (ha : 181590529≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤267024384
  · exact from_row capve135227f9f (by decide : (2325823242187+1)^432≤181590529^647) ha h
  · exact piece14 n (by omega) hb

private theorem piece16 (n : ℕ) (ha : 134266881≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤181590528
  · exact from_row capv2ceba5b27c (by decide : (1456895201593+1)^432≤134266881^647) ha h
  · exact piece15 n (by omega) hb

private theorem piece17 (n : ℕ) (ha : 100222977≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤134266880
  · exact from_row capvf6c1ada306 (by decide : (940143839062+1)^432≤100222977^647) ha h
  · exact piece16 n (by omega) hb

private theorem piece18 (n : ℕ) (ha : 81773057≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤100222976
  · exact from_row capv04a071c8ef (by decide : (672639567187+1)^432≤81773057^647) ha h
  · exact piece17 n (by omega) hb

private theorem piece19 (n : ℕ) (ha : 70687745≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤81773056
  · exact from_row capv1b82568c1d (by decide : (507689081325+1)^432≤70687745^647) ha h
  · exact piece18 n (by omega) hb

private theorem piece20 (n : ℕ) (ha : 58752001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤70687744
  · exact from_row capvc13acd82f1 (by decide : (419395328051+1)^432≤58752001^647) ha h
  · exact piece19 n (by omega) hb

private theorem piece21 (n : ℕ) (ha : 46836737≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤58752000
  · exact from_row capv9f2d2b61e5 (by decide : (288325195312+1)^432≤46836737^647) ha h
  · exact piece20 n (by omega) hb

private theorem piece22 (n : ℕ) (ha : 41322497≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤46836736
  · exact from_row capvf43b33d8c4 (by decide : (236429074965+1)^432≤41322497^647) ha h
  · exact piece21 n (by omega) hb

private theorem piece23 (n : ℕ) (ha : 35692545≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤41322496
  · exact from_row Erdos142Nroot.seedRow35 (by decide : (194530684507+1)^432≤35692545^647) ha h
  · exact piece22 n (by omega) hb

private theorem piece24 (n : ℕ) (ha : 30052353≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤35692544
  · exact from_row capvd4334d0ab9 (by decide : (155054882812+1)^432≤30052353^647) ha h
  · exact piece23 n (by omega) hb

private theorem piece25 (n : ℕ) (ha : 27611137≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤30052352
  · exact from_row capve15d5733b6 (by decide : (127376722807+1)^432≤27611137^647) ha h
  · exact piece24 n (by omega) hb

private theorem piece26 (n : ℕ) (ha : 24840705≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤27611136
  · exact from_row Erdos142Nroot.seedRow33 (by decide : (113706914062+1)^432≤24840705^647) ha h
  · exact piece25 n (by omega) hb

private theorem piece27 (n : ℕ) (ha : 23623681≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤24840704
  · exact from_row capvfaba64515f (by decide : (100560570637+1)^432≤23623681^647) ha h
  · exact piece26 n (by omega) hb

private theorem piece28 (n : ℕ) (ha : 21863425≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤23623680
  · exact from_row Erdos142Nroot.seedRow32 (by decide : (90780986103+1)^432≤21863425^647) ha h
  · exact piece27 n (by omega) hb

private theorem piece29 (n : ℕ) (ha : 20418561≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤21863424
  · exact from_row capv883429290a (by decide : (83385070312+1)^432≤20418561^647) ha h
  · exact piece28 n (by omega) hb

private theorem piece30 (n : ℕ) (ha : 18776065≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤20418560
  · exact from_row weakv72b4467563 (by decide : (74275352266+1)^432≤18776065^647) ha h
  · exact piece29 n (by omega) hb

private theorem piece31 (n : ℕ) (ha : 16883713≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤18776064
  · exact from_row weakv6f4df2d711 (by decide : (65272279264+1)^432≤16883713^647) ha h
  · exact piece30 n (by omega) hb

private theorem piece32 (n : ℕ) (ha : 15822849≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤16883712
  · exact from_row weakva44236f481 (by decide : (56269206262+1)^432≤15822849^647) ha h
  · exact piece31 n (by omega) hb

private theorem piece33 (n : ℕ) (ha : 14387201≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤15822848
  · exact from_row weakv11410099d8 (by decide : (51767669761+1)^432≤14387201^647) ha h
  · exact piece32 n (by omega) hb

private theorem piece34 (n : ℕ) (ha : 13132033≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤14387200
  · exact from_row weakv826b8a8f42 (by decide : (45583838437+1)^432≤13132033^647) ha h
  · exact piece33 n (by omega) hb

private theorem piece35 (n : ℕ) (ha : 12435457≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤13132032
  · exact from_row weakv70b4f2f929 (by decide : (40244753812+1)^432≤12435457^647) ha h
  · exact piece34 n (by omega) hb

private theorem piece36 (n : ℕ) (ha : 11983873≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤12435456
  · exact from_row weakv3bb59ad07d (by decide : (38263060258+1)^432≤11983873^647) ha h
  · exact piece35 n (by omega) hb

private theorem piece37 (n : ℕ) (ha : 11286529≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤11983872
  · exact from_row weakv03a30764ae (by decide : (33761523757+1)^432≤11286529^647) ha h
  · exact piece36 n (by omega) hb

private theorem piece38 (n : ℕ) (ha : 10518529≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤11286528
  · exact from_row weakv7d321767d4 (by decide : (32813884687+1)^432≤10518529^647) ha h
  · exact piece37 n (by omega) hb

private theorem piece39 (n : ℕ) (ha : 10030071≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤10518528
  · exact from_row weakv00f83bcafd (by decide : (30166865437+1)^432≤10030071^647) ha h
  · exact piece38 n (by omega) hb

private theorem piece40 (n : ℕ) (ha : 9202689≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤10030070
  · exact from_row newv65872e9e62 (by decide : (26754804308+1)^432≤9202689^647) ha h
  · exact piece39 n (by omega) hb

private theorem piece41 (n : ℕ) (ha : 8551937≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤9202688
  · exact from_row weakve376ca1509 (by decide : (24088800697+1)^432≤8551937^647) ha h
  · exact piece40 n (by omega) hb

private theorem piece42 (n : ℕ) (ha : 8000001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤8551936
  · exact from_row weakve5a71a0b75 (by decide : (21484606027+1)^432≤8000001^647) ha h
  · exact piece41 n (by omega) hb

private theorem piece43 (n : ℕ) (ha : 7552001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤8000000
  · exact from_row newv1f55810604 (by decide : (19876499429+1)^432≤7552001^647) ha h
  · exact piece42 n (by omega) hb

private theorem piece44 (n : ℕ) (ha : 7286785≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤7552000
  · exact from_row newvb3814cad53 (by decide : (18857452554+1)^432≤7286785^647) ha h
  · exact piece43 n (by omega) hb

private theorem piece45 (n : ℕ) (ha : 6777857≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤7286784
  · exact from_row weakvf979086773 (by decide : (16710249132+1)^432≤6777857^647) ha h
  · exact piece44 n (by omega) hb

private theorem piece46 (n : ℕ) (ha : 6204417≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤6777856
  · exact from_row weakvb2959e9535 (by decide : (14800506374+1)^432≤6204417^647) ha h
  · exact piece45 n (by omega) hb

private theorem piece47 (n : ℕ) (ha : 5859841≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤6204416
  · exact from_row weakvba7506795d (by decide : (12890763616+1)^432≤5859841^647) ha h
  · exact piece46 n (by omega) hb

private theorem piece48 (n : ℕ) (ha : 5515265≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤5859840
  · exact from_row weakva0f08e02d4 (by decide : (11935892237+1)^432≤5515265^647) ha h
  · exact piece47 n (by omega) hb

private theorem piece49 (n : ℕ) (ha : 5146113≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤5515264
  · exact from_row weakvb103e0725f (by decide : (10981020858+1)^432≤5146113^647) ha h
  · exact piece48 n (by omega) hb

private theorem piece50 (n : ℕ) (ha : 4864001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤5146112
  · exact from_row weakv18f0d0038f (by decide : (10026149479+1)^432≤4864001^647) ha h
  · exact piece49 n (by omega) hb

private theorem piece51 (n : ℕ) (ha : 4608001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤4864000
  · exact from_row newv32773b6ea1 (by decide : (9498858804+1)^432≤4608001^647) ha h
  · exact piece50 n (by omega) hb

private theorem piece52 (n : ℕ) (ha : 4373505≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤4608000
  · exact from_row newvd42a3613e5 (by decide : (8791765054+1)^432≤4373505^647) ha h
  · exact piece51 n (by omega) hb

private theorem piece53 (n : ℕ) (ha : 4032001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤4373504
  · exact from_row weakv7f6900995c (by decide : (7772723887+1)^432≤4032001^647) ha h
  · exact piece52 n (by omega) hb

private theorem piece54 (n : ℕ) (ha : 3872257≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤4032000
  · exact from_row Erdos142Nroot.rowve2f1615522 (by decide : (7273593179+1)^432≤3872257^647) ha h
  · exact piece53 n (by omega) hb

private theorem piece55 (n : ℕ) (ha : 3595009≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3872256
  · exact from_row weakvcf9ffce907 (by decide : (6576920212+1)^432≤3595009^647) ha h
  · exact piece54 n (by omega) hb

private theorem piece56 (n : ℕ) (ha : 3392001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3595008
  · exact from_row weakvdb2b12e62e (by decide : (5992305082+1)^432≤3392001^647) ha h
  · exact piece55 n (by omega) hb

private theorem piece57 (n : ℕ) (ha : 3255809≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3392000
  · exact from_row Erdos142Nroot.rowv961b580da2 (by decide : (5651436929+1)^432≤3255809^647) ha h
  · exact piece56 n (by omega) hb

private theorem piece58 (n : ℕ) (ha : 3132161≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3255808
  · exact from_row weakv727fe9f253 (by decide : (5115382387+1)^432≤3132161^647) ha h
  · exact piece57 n (by omega) hb

private theorem piece59 (n : ℕ) (ha : 2980353≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3132160
  · exact from_row weakv525aa51424 (by decide : (4823074822+1)^432≤2980353^647) ha h
  · exact piece58 n (by omega) hb

private theorem piece60 (n : ℕ) (ha : 2764801≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2980352
  · exact from_row weakv8e4df1b4eb (by decide : (4356914062+1)^432≤2764801^647) ha h
  · exact piece59 n (by omega) hb

private theorem piece61 (n : ℕ) (ha : 2653697≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2764800
  · exact from_row Erdos142Nroot.rowvda3b28b7c2 (by decide : (4042343270+1)^432≤2653697^647) ha h
  · exact piece60 n (by omega) hb

private theorem piece62 (n : ℕ) (ha : 2496001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2653696
  · exact from_row weakva5af20f8e3 (by decide : (3751280417+1)^432≤2496001^647) ha h
  · exact piece61 n (by omega) hb

private theorem piece63 (n : ℕ) (ha : 2364929≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2496000
  · exact from_row newv7febcfc8dd (by decide : (3509358804+1)^432≤2364929^647) ha h
  · exact piece62 n (by omega) hb

private theorem piece64 (n : ℕ) (ha : 2248193≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2364928
  · exact from_row weakva5cf2e7ff8 (by decide : (3108203774+1)^432≤2248193^647) ha h
  · exact piece63 n (by omega) hb

private theorem piece65 (n : ℕ) (ha : 2126337≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2248192
  · exact from_row weakv8320dcc9ad (by decide : (2893844893+1)^432≤2126337^647) ha h
  · exact piece64 n (by omega) hb

private theorem piece66 (n : ℕ) (ha : 2048001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2126336
  · exact from_row weakv6c2bfc0581 (by decide : (2679486012+1)^432≤2048001^647) ha h
  · exact piece65 n (by omega) hb

private theorem piece67 (n : ℕ) (ha : 1920001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2048000
  · exact from_row Erdos142Nroot.rowv4e09b08fb2 (by decide : (2531905679+1)^432≤1920001^647) ha h
  · exact piece66 n (by omega) hb

private theorem piece68 (n : ℕ) (ha : 1861121≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1920000
  · exact from_row Erdos142Nroot.rowva6c7b2f3a2 (by decide : (2365530679+1)^432≤1861121^647) ha h
  · exact piece67 n (by omega) hb

private theorem piece69 (n : ℕ) (ha : 1792001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1861120
  · exact from_row weakvad782bcd18 (by decide : (2250768250+1)^432≤1792001^647) ha h
  · exact piece68 n (by omega) hb

private theorem piece70 (n : ℕ) (ha : 1728001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1792000
  · exact from_row Erdos142Nroot.rowvc572fb6ee2 (by decide : (2157561929+1)^432≤1728001^647) ha h
  · exact piece69 n (by omega) hb

private theorem piece71 (n : ℕ) (ha : 1664001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1728000
  · exact from_row Erdos142Nroot.rowv17190adc99 (by decide : (2074374429+1)^432≤1664001^647) ha h
  · exact piece70 n (by omega) hb

private theorem piece72 (n : ℕ) (ha : 1609375≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1664000
  · exact from_row Erdos142Nroot.rowv343677eeae (by decide : (1970390054+1)^432≤1609375^647) ha h
  · exact piece71 n (by omega) hb

private theorem piece73 (n : ℕ) (ha : 1601143≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1609374
  · exact from_row newvc4df734f55 (by decide : (1955862752+1)^432≤1601143^647) ha h
  · exact piece72 n (by omega) hb

private theorem piece74 (n : ℕ) (ha : 1592458≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1601142
  · exact from_row newvdaebf97135 (by decide : (1925448898+1)^432≤1592458^647) ha h
  · exact piece73 n (by omega) hb

private theorem piece75 (n : ℕ) (ha : 1566977≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1592457
  · exact from_row newvf881bbd33e (by decide : (1857588777+1)^432≤1566977^647) ha h
  · exact piece74 n (by omega) hb

private theorem piece76 (n : ℕ) (ha : 1536001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1566976
  · exact from_row weakvffa27a39f3 (by decide : (1822050488+1)^432≤1536001^647) ha h
  · exact piece75 n (by omega) hb

private theorem piece77 (n : ℕ) (ha : 1479842≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1536000
  · exact from_row Erdos142Nroot.rowvc1cda936ed (by decide : (1741624429+1)^432≤1479842^647) ha h
  · exact piece76 n (by omega) hb

private theorem piece78 (n : ℕ) (ha : 1472001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1479841
  · exact from_row newvafd0b2bce2 (by decide : (1727023650+1)^432≤1472001^647) ha h
  · exact piece77 n (by omega) hb

private theorem piece79 (n : ℕ) (ha : 1458516≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1472000
  · exact from_row Erdos142Nroot.rowv32c4db8183 (by decide : (1700030679+1)^432≤1458516^647) ha h
  · exact piece78 n (by omega) hb

private theorem piece80 (n : ℕ) (ha : 1453659≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1458515
  · exact from_row newva9e9b26870 (by decide : (1678827053+1)^432≤1453659^647) ha h
  · exact piece79 n (by omega) hb

private theorem piece81 (n : ℕ) (ha : 1442689≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1453658
  · exact from_row newv6dbbcd94aa (by decide : (1674818282+1)^432≤1442689^647) ha h
  · exact piece80 n (by omega) hb

private theorem piece82 (n : ℕ) (ha : 1437313≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1442688
  · exact from_row sparsevb9e3aac845 (by decide : (1646665949+1)^432≤1437313^647) ha h
  · exact piece81 n (by omega) hb

private theorem piece83 (n : ℕ) (ha : 1421185≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1437312
  · exact from_row sparsevb85e9628d7 (by decide : (1627178778+1)^432≤1421185^647) ha h
  · exact piece82 n (by omega) hb

private theorem piece84 (n : ℕ) (ha : 1408001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1421184
  · exact from_row sparsev832aa64c67 (by decide : (1607691607+1)^432≤1408001^647) ha h
  · exact piece83 n (by omega) hb

private theorem piece85 (n : ℕ) (ha : 1382401≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1408000
  · exact from_row Erdos142Nroot.rowvd682ba58b9 (by decide : (1533655679+1)^432≤1382401^647) ha h
  · exact piece84 n (by omega) hb

private theorem piece86 (n : ℕ) (ha : 1313281≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1382400
  · exact from_row newv3169df3fb0 (by decide : (1395392645+1)^432≤1313281^647) ha h
  · exact piece85 n (by omega) hb

private theorem piece87 (n : ℕ) (ha : 1249705≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1313280
  · exact from_row newv1da42a311f (by decide : (1334432570+1)^432≤1249705^647) ha h
  · exact piece86 n (by omega) hb

private theorem piece88 (n : ℕ) (ha : 1216001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1249704
  · exact from_row newv67eec1a642 (by decide : (1296818432+1)^432≤1216001^647) ha h
  · exact piece87 n (by omega) hb

private theorem piece89 (n : ℕ) (ha : 1183474≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1216000
  · exact from_row newv06e925660d (by decide : (1200905679+1)^432≤1183474^647) ha h
  · exact piece88 n (by omega) hb

private theorem piece90 (n : ℕ) (ha : 1152001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1183473
  · exact from_row newv4f637a37af (by decide : (1192262114+1)^432≤1152001^647) ha h
  · exact piece89 n (by omega) hb

private theorem piece91 (n : ℕ) (ha : 1128227≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1152000
  · exact from_row newv2483e952a2 (by decide : (1117718179+1)^432≤1128227^647) ha h
  · exact piece90 n (by omega) hb

private theorem piece92 (n : ℕ) (ha : 1097074≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1128226
  · exact from_row newv4780aef734 (by decide : (1111161543+1)^432≤1097074^647) ha h
  · exact piece91 n (by omega) hb

private theorem piece93 (n : ℕ) (ha : 1092313≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1097073
  · exact from_row newvdca76c68de (by decide : (1103175864+1)^432≤1092313^647) ha h
  · exact piece92 n (by omega) hb

private theorem piece94 (n : ℕ) (ha : 1088001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1092312
  · exact from_row newv68e4036b0c (by decide : (1096612182+1)^432≤1088001^647) ha h
  · exact piece93 n (by omega) hb

private theorem piece95 (n : ℕ) (ha : 1062721≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1088000
  · exact from_row newvd187ae9d4b (by decide : (1055327554+1)^432≤1062721^647) ha h
  · exact piece94 n (by omega) hb

private theorem piece96 (n : ℕ) (ha : 1024001≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1062720
  · exact from_row newv66379a8558 (by decide : (1002895320+1)^432≤1024001^647) ha h
  · exact piece95 n (by omega) hb

private theorem piece97 (n : ℕ) (ha : 917071≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1024000
  · exact from_row newv72b9072d13 (by decide : (847358804+1)^432≤917071^647) ha h
  · exact piece96 n (by omega) hb

private theorem piece98 (n : ℕ) (ha : 893534≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤917070
  · exact from_row newv03050d1b9b (by decide : (815015708+1)^432≤893534^647) ha h
  · exact piece97 n (by omega) hb

private theorem piece99 (n : ℕ) (ha : 839173≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤893533
  · exact from_row Erdos142Nroot.rowvb32a076a8b (by decide : (742963422+1)^432≤839173^647) ha h
  · exact piece98 n (by omega) hb

private theorem piece100 (n : ℕ) (ha : 828416≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤839172
  · exact from_row newvca06503ce6 (by decide : (728747293+1)^432≤828416^647) ha h
  · exact piece99 n (by omega) hb

private theorem piece101 (n : ℕ) (ha : 790860≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤828415
  · exact from_row newv3fd75e8822 (by decide : (659412928+1)^432≤790860^647) ha h
  · exact piece100 n (by omega) hb

private theorem piece102 (n : ℕ) (ha : 752898≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤790859
  · exact from_row newv72f68077e8 (by decide : (620061285+1)^432≤752898^647) ha h
  · exact piece101 n (by omega) hb

private theorem piece103 (n : ℕ) (ha : 729174≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤752897
  · exact from_row newv5d7c89fb77 (by decide : (601246327+1)^432≤729174^647) ha h
  · exact piece102 n (by omega) hb

private theorem piece104 (n : ℕ) (ha : 720044≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤729173
  · exact from_row newvf5bc6d5540 (by decide : (563972247+1)^432≤720044^647) ha h
  · exact piece103 n (by omega) hb

private theorem piece105 (n : ℕ) (ha : 693615≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤720043
  · exact from_row Erdos142Nroot.rowv3f4fb5f27f (by decide : (558566528+1)^432≤693615^647) ha h
  · exact piece104 n (by omega) hb

private theorem piece106 (n : ℕ) (ha : 678240≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤693614
  · exact from_row newv5446f262b5 (by decide : (532653602+1)^432≤678240^647) ha h
  · exact piece105 n (by omega) hb

private theorem piece107 (n : ℕ) (ha : 653278≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤678239
  · exact from_row Erdos142Nroot.rowv33c2108ec1 (by decide : (507284776+1)^432≤653278^647) ha h
  · exact piece106 n (by omega) hb

private theorem piece108 (n : ℕ) (ha : 636065≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤653277
  · exact from_row newv115bc92917 (by decide : (488136896+1)^432≤636065^647) ha h
  · exact piece107 n (by omega) hb

private theorem piece109 (n : ℕ) (ha : 621802≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤636064
  · exact from_row Erdos142Nroot.rowv550e41f6e2 (by decide : (474234652+1)^432≤621802^647) ha h
  · exact piece108 n (by omega) hb

private theorem piece110 (n : ℕ) (ha : 608129≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤621801
  · exact from_row newv2bb39ba2d1 (by decide : (452094494+1)^432≤608129^647) ha h
  · exact piece109 n (by omega) hb

private theorem piece111 (n : ℕ) (ha : 595100≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤608128
  · exact from_row Erdos142Nroot.rowv51aec49f2a (by decide : (444066596+1)^432≤595100^647) ha h
  · exact piece110 n (by omega) hb

private theorem piece112 (n : ℕ) (ha : 587842≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤595099
  · exact from_row newv9a909d6619 (by decide : (435980362+1)^432≤587842^647) ha h
  · exact piece111 n (by omega) hb

private theorem piece113 (n : ℕ) (ha : 577347≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤587841
  · exact from_row newv4fd7fe9889 (by decide : (412606975+1)^432≤577347^647) ha h
  · exact piece112 n (by omega) hb

private theorem piece114 (n : ℕ) (ha : 562211≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤577346
  · exact from_row newv12bd4e4157 (by decide : (408572568+1)^432≤562211^647) ha h
  · exact piece113 n (by omega) hb

private theorem piece115 (n : ℕ) (ha : 557267≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤562210
  · exact from_row newvca9ed98df9 (by decide : (403222486+1)^432≤557267^647) ha h
  · exact piece114 n (by omega) hb

private theorem piece116 (n : ℕ) (ha : 555337≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤557266
  · exact from_row newv84c18fcd0b (by decide : (401288912+1)^432≤555337^647) ha h
  · exact piece115 n (by omega) hb

private theorem piece117 (n : ℕ) (ha : 554473≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤555336
  · exact from_row newv6804cea329 (by decide : (399987279+1)^432≤554473^647) ha h
  · exact piece116 n (by omega) hb

private theorem piece118 (n : ℕ) (ha : 552775≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤554472
  · exact from_row newv4d8a1edb37 (by decide : (395709379+1)^432≤552775^647) ha h
  · exact piece117 n (by omega) hb

private theorem piece119 (n : ℕ) (ha : 545035≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤552774
  · exact from_row newv521ca25ab4 (by decide : (390082518+1)^432≤545035^647) ha h
  · exact piece118 n (by omega) hb

private theorem piece120 (n : ℕ) (ha : 536770≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤545034
  · exact from_row newv6474f32b92 (by decide : (380501993+1)^432≤536770^647) ha h
  · exact piece119 n (by omega) hb

private theorem piece121 (n : ℕ) (ha : 523657≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤536769
  · exact from_row newv68e306b8cf (by decide : (361968686+1)^432≤523657^647) ha h
  · exact piece120 n (by omega) hb

private theorem piece122 (n : ℕ) (ha : 511200≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤523656
  · exact from_row newv2c584305b6 (by decide : (354189060+1)^432≤511200^647) ha h
  · exact piece121 n (by omega) hb

private theorem piece123 (n : ℕ) (ha : 451714≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤511199
  · exact from_row newv0e4402eab7 (by decide : (285811824+1)^432≤451714^647) ha h
  · exact piece122 n (by omega) hb

private theorem piece124 (n : ℕ) (ha : 432528≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤451713
  · exact from_row newv94c5fc8485 (by decide : (270599339+1)^432≤432528^647) ha h
  · exact piece123 n (by omega) hb

private theorem piece125 (n : ℕ) (ha : 416742≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤432527
  · exact from_row Erdos142Nroot.rowv0196279168 (by decide : (260164318+1)^432≤416742^647) ha h
  · exact piece124 n (by omega) hb

private theorem piece126 (n : ℕ) (ha : 403083≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤416741
  · exact from_row newv6cb0f77c59 (by decide : (247770972+1)^432≤403083^647) ha h
  · exact piece125 n (by omega) hb

private theorem piece127 (n : ℕ) (ha : 386109≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤403082
  · exact from_row newv42d5cf6850 (by decide : (227382101+1)^432≤386109^647) ha h
  · exact piece126 n (by omega) hb

private theorem piece128 (n : ℕ) (ha : 356156≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤386108
  · exact from_row Erdos142Nroot.rowv4d6d9d1e1b (by decide : (205864305+1)^432≤356156^647) ha h
  · exact piece127 n (by omega) hb

private theorem piece129 (n : ℕ) (ha : 338510≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤356155
  · exact from_row newv3973597176 (by decide : (186974603+1)^432≤338510^647) ha h
  · exact piece128 n (by omega) hb

private theorem piece130 (n : ℕ) (ha : 326356≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤338509
  · exact from_row newv852376437a (by decide : (180242007+1)^432≤326356^647) ha h
  · exact piece129 n (by omega) hb

private theorem piece131 (n : ℕ) (ha : 318114≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤326355
  · exact from_row newvfeadcdcba8 (by decide : (173992403+1)^432≤318114^647) ha h
  · exact piece130 n (by omega) hb

private theorem piece132 (n : ℕ) (ha : 314226≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤318113
  · exact from_row newv539d065db3 (by decide : (170655264+1)^432≤314226^647) ha h
  · exact piece131 n (by omega) hb

private theorem piece133 (n : ℕ) (ha : 312267≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤314225
  · exact from_row newvc8d7bb4a53 (by decide : (169340992+1)^432≤312267^647) ha h
  · exact piece132 n (by omega) hb

private theorem piece134 (n : ℕ) (ha : 309699≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤312266
  · exact from_row newv6b681bc529 (by decide : (167015868+1)^432≤309699^647) ha h
  · exact piece133 n (by omega) hb

private theorem piece135 (n : ℕ) (ha : 303242≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤309698
  · exact from_row newv0f8bfbea1b (by decide : (154067182+1)^432≤303242^647) ha h
  · exact piece134 n (by omega) hb

private theorem piece136 (n : ℕ) (ha : 291493≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤303241
  · exact from_row Erdos142Nroot.rowvc94bf48ce2 (by decide : (152503175+1)^432≤291493^647) ha h
  · exact piece135 n (by omega) hb

private theorem piece137 (n : ℕ) (ha : 287846≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤291492
  · exact from_row newvda6414f53a (by decide : (141844768+1)^432≤287846^647) ha h
  · exact piece136 n (by omega) hb

private theorem piece138 (n : ℕ) (ha : 275957≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤287845
  · exact from_row newv997b25782a (by decide : (140335536+1)^432≤275957^647) ha h
  · exact piece137 n (by omega) hb

private theorem piece139 (n : ℕ) (ha : 266126≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤275956
  · exact from_row newv15f6958ec8 (by decide : (130162667+1)^432≤266126^647) ha h
  · exact piece138 n (by omega) hb

private theorem piece140 (n : ℕ) (ha : 255936≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤266125
  · exact from_row newvba662025f0 (by decide : (123809961+1)^432≤255936^647) ha h
  · exact piece139 n (by omega) hb

private theorem piece141 (n : ℕ) (ha : 222475≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤255935
  · exact from_row Erdos142Nroot.rowva5a9fa6329 (by decide : (98669778+1)^432≤222475^647) ha h
  · exact piece140 n (by omega) hb

private theorem piece142 (n : ℕ) (ha : 204736≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤222474
  · exact from_row newv8dab67385c (by decide : (89994193+1)^432≤204736^647) ha h
  · exact piece141 n (by omega) hb

private theorem piece143 (n : ℕ) (ha : 199783≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤204735
  · exact from_row newv9f12f8b340 (by decide : (82561653+1)^432≤199783^647) ha h
  · exact piece142 n (by omega) hb

private theorem piece144 (n : ℕ) (ha : 178360≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤199782
  · exact from_row newv244835ef15 (by decide : (72270923+1)^432≤178360^647) ha h
  · exact piece143 n (by omega) hb

private theorem piece145 (n : ℕ) (ha : 174093≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤178359
  · exact from_row newv80c317d8f6 (by decide : (64531699+1)^432≤174093^647) ha h
  · exact piece144 n (by omega) hb

private theorem piece146 (n : ℕ) (ha : 161467≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤174092
  · exact from_row newv722a58a3c6 (by decide : (62965143+1)^432≤161467^647) ha h
  · exact piece145 n (by omega) hb

private theorem piece147 (n : ℕ) (ha : 155140≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤161466
  · exact from_row newv0388e6ae9b (by decide : (57828768+1)^432≤155140^647) ha h
  · exact piece146 n (by omega) hb

private theorem piece148 (n : ℕ) (ha : 148665≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤155139
  · exact from_row Erdos142Nroot.rowvef0b18249b (by decide : (55639185+1)^432≤148665^647) ha h
  · exact piece147 n (by omega) hb

private theorem piece149 (n : ℕ) (ha : 140787≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤148664
  · exact from_row newvbe0d2fc524 (by decide : (51098132+1)^432≤140787^647) ha h
  · exact piece148 n (by omega) hb

private theorem piece150 (n : ℕ) (ha : 137427≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤140786
  · exact from_row newv0b72d69999 (by decide : (47957643+1)^432≤137427^647) ha h
  · exact piece149 n (by omega) hb

private theorem piece151 (n : ℕ) (ha : 128340≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤137426
  · exact from_row newv5d0efd9226 (by decide : (43502859+1)^432≤128340^647) ha h
  · exact piece150 n (by omega) hb

private theorem piece152 (n : ℕ) (ha : 124549≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤128339
  · exact from_row newveab8f01375 (by decide : (41450835+1)^432≤124549^647) ha h
  · exact piece151 n (by omega) hb

private theorem piece153 (n : ℕ) (ha : 110067≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤124548
  · exact from_row newv4400911c73 (by decide : (35514455+1)^432≤110067^647) ha h
  · exact piece152 n (by omega) hb

private theorem piece154 (n : ℕ) (ha : 101166≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤110066
  · exact from_row newv409de6db40 (by decide : (30819918+1)^432≤101166^647) ha h
  · exact piece153 n (by omega) hb

private theorem piece155 (n : ℕ) (ha : 98857≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤101165
  · exact from_row newv81648bb40c (by decide : (27537411+1)^432≤98857^647) ha h
  · exact piece154 n (by omega) hb

private theorem piece156 (n : ℕ) (ha : 88995≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤98856
  · exact from_row newv1758467321 (by decide : (25752985+1)^432≤88995^647) ha h
  · exact piece155 n (by omega) hb

private theorem piece157 (n : ℕ) (ha : 86329≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤88994
  · exact from_row newve45dc13286 (by decide : (22568593+1)^432≤86329^647) ha h
  · exact piece156 n (by omega) hb

private theorem piece158 (n : ℕ) (ha : 80487≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤86328
  · exact from_row newv5673aea5bb (by decide : (21607870+1)^432≤80487^647) ha h
  · exact piece157 n (by omega) hb

private theorem piece159 (n : ℕ) (ha : 78097≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤80486
  · exact from_row newv4d4c80c879 (by decide : (19826687+1)^432≤78097^647) ha h
  · exact piece158 n (by omega) hb

private theorem piece160 (n : ℕ) (ha : 72942≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤78096
  · exact from_row newvdebede3b82 (by decide : (19178285+1)^432≤72942^647) ha h
  · exact piece159 n (by omega) hb

private theorem piece161 (n : ℕ) (ha : 68961≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤72941
  · exact from_row newv8cb2251ddc (by decide : (17574522+1)^432≤68961^647) ha h
  · exact piece160 n (by omega) hb

private theorem piece162 (n : ℕ) (ha : 61436≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤68960
  · exact from_row newv303d082c0a (by decide : (14697096+1)^432≤61436^647) ha h
  · exact piece161 n (by omega) hb

private theorem piece163 (n : ℕ) (ha : 55568≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤61435
  · exact from_row newv2d90c9251a (by decide : (12721678+1)^432≤55568^647) ha h
  · exact piece162 n (by omega) hb

private theorem piece164 (n : ℕ) (ha : 54366≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤55567
  · exact from_row newv74b90c7202 (by decide : (11304718+1)^432≤54366^647) ha h
  · exact piece163 n (by omega) hb

private theorem piece165 (n : ℕ) (ha : 50497≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤54365
  · exact from_row newv0202ce09c9 (by decide : (10946111+1)^432≤50497^647) ha h
  · exact piece164 n (by omega) hb

private theorem piece166 (n : ℕ) (ha : 49059≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤50496
  · exact from_row newvbfd6a8516e (by decide : (9178185+1)^432≤49059^647) ha h
  · exact piece165 n (by omega) hb

private theorem piece167 (n : ℕ) (ha : 44365≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤49058
  · exact from_row newvba17435f2a (by decide : (9108907+1)^432≤44365^647) ha h
  · exact piece166 n (by omega) hb

private theorem piece168 (n : ℕ) (ha : 40745≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤44364
  · exact from_row newvfcc55327c2 (by decide : (7825955+1)^432≤40745^647) ha h
  · exact piece167 n (by omega) hb

private theorem piece169 (n : ℕ) (ha : 39607≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤40744
  · exact from_row newv540712b2a3 (by decide : (7132232+1)^432≤39607^647) ha h
  · exact piece168 n (by omega) hb

private theorem piece170 (n : ℕ) (ha : 36304≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤39606
  · exact from_row newv9c42026446 (by decide : (6746312+1)^432≤36304^647) ha h
  · exact piece169 n (by omega) hb

private theorem piece171 (n : ℕ) (ha : 34426≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤36303
  · exact from_row newvf8466ba586 (by decide : (6086950+1)^432≤34426^647) ha h
  · exact piece170 n (by omega) hb

private theorem piece172 (n : ℕ) (ha : 29998≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤34425
  · exact from_row newv582ff03698 (by decide : (5072290+1)^432≤29998^647) ha h
  · exact piece171 n (by omega) hb

private theorem piece173 (n : ℕ) (ha : 29184≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤29997
  · exact from_row newve32db2e4e3 (by decide : (4347386+1)^432≤29184^647) ha h
  · exact piece172 n (by omega) hb

private theorem piece174 (n : ℕ) (ha : 26954≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤29183
  · exact from_row newv882ed10bec (by decide : (4320625+1)^432≤26954^647) ha h
  · exact piece173 n (by omega) hb

private theorem piece175 (n : ℕ) (ha : 24501≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤26953
  · exact from_row newvd03f6e1417 (by decide : (3716433+1)^432≤24501^647) ha h
  · exact piece174 n (by omega) hb

private theorem piece176 (n : ℕ) (ha : 21478≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤24500
  · exact from_row newv161533f6f7 (by decide : (3038015+1)^432≤21478^647) ha h
  · exact piece175 n (by omega) hb

private theorem piece177 (n : ℕ) (ha : 20776≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤21477
  · exact from_row newv7a3da74b04 (by decide : (2668236+1)^432≤20776^647) ha h
  · exact piece176 n (by omega) hb

private theorem piece178 (n : ℕ) (ha : 18224≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤20775
  · exact from_row Erdos142Nroot.rowv6baa8c8571 (by decide : (2400528+1)^432≤18224^647) ha h
  · exact piece177 n (by omega) hb

private theorem piece179 (n : ℕ) (ha : 16556≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤18223
  · exact from_row newv3e41b773bd (by decide : (2050775+1)^432≤16556^647) ha h
  · exact piece178 n (by omega) hb

private theorem piece180 (n : ℕ) (ha : 15039≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤16555
  · exact from_row newvcdcc4249d0 (by decide : (1794786+1)^432≤15039^647) ha h
  · exact piece179 n (by omega) hb

private theorem piece181 (n : ℕ) (ha : 14565≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤15038
  · exact from_row newvc9bbacff03 (by decide : (1588588+1)^432≤14565^647) ha h
  · exact piece180 n (by omega) hb

private theorem piece182 (n : ℕ) (ha : 13273≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤14564
  · exact from_row Erdos142Nroot.rowva49eaf90c9 (by decide : (1493280+1)^432≤13273^647) ha h
  · exact piece181 n (by omega) hb

private theorem piece183 (n : ℕ) (ha : 12220≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤13272
  · exact from_row newv8c59ce7cdb (by decide : (1306541+1)^432≤12220^647) ha h
  · exact piece182 n (by omega) hb

private theorem piece184 (n : ℕ) (ha : 10343≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤12219
  · exact from_row newvd480b51b51 (by decide : (1015660+1)^432≤10343^647) ha h
  · exact piece183 n (by omega) hb

private theorem piece185 (n : ℕ) (ha : 10029≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤10342
  · exact from_row newvb6e11d103b (by decide : (925748+1)^432≤10029^647) ha h
  · exact piece184 n (by omega) hb

private theorem piece186 (n : ℕ) (ha : 8923≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤10028
  · exact from_row Erdos142Nroot.rowvd8f4843473 (by decide : (805330+1)^432≤8923^647) ha h
  · exact piece185 n (by omega) hb

private theorem piece187 (n : ℕ) (ha : 7900≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤8922
  · exact from_row newv0e9d518f7d (by decide : (681451+1)^432≤7900^647) ha h
  · exact piece186 n (by omega) hb

private theorem piece188 (n : ℕ) (ha : 7713≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤7899
  · exact from_row newv1b12b3c741 (by decide : (618560+1)^432≤7713^647) ha h
  · exact piece187 n (by omega) hb

private theorem piece189 (n : ℕ) (ha : 6916≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤7712
  · exact from_row newv1c7562d7ef (by decide : (558426+1)^432≤6916^647) ha h
  · exact piece188 n (by omega) hb

private theorem piece190 (n : ℕ) (ha : 6236≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤6915
  · exact from_row seedfringe8863c477 (by decide : (478347+1)^432≤6236^647) ha h
  · exact piece189 n (by omega) hb

private theorem piece191 (n : ℕ) (ha : 5058≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤6235
  · exact from_row newvd17e85d3f7 (by decide : (352453+1)^432≤5058^647) ha h
  · exact piece190 n (by omega) hb

private theorem piece192 (n : ℕ) (ha : 4900≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤5057
  · exact from_row seedfringe2ae0f87e (by decide : (281977+1)^432≤4900^647) ha h
  · exact piece191 n (by omega) hb

private theorem piece193 (n : ℕ) (ha : 4107≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤4899
  · exact from_row Erdos142Nroot.rowv81cef8ee90 (by decide : (257760+1)^432≤4107^647) ha h
  · exact piece192 n (by omega) hb

private theorem piece194 (n : ℕ) (ha : 3643≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤4106
  · exact from_row newve9db3c8747 (by decide : (215168+1)^432≤3643^647) ha h
  · exact piece193 n (by omega) hb

private theorem piece195 (n : ℕ) (ha : 3288≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3642
  · exact from_row newv2ba6227411 (by decide : (183065+1)^432≤3288^647) ha h
  · exact piece194 n (by omega) hb

private theorem piece196 (n : ℕ) (ha : 3201≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3287
  · exact from_row newvf2dc87faaa (by decide : (156014+1)^432≤3201^647) ha h
  · exact piece195 n (by omega) hb

private theorem piece197 (n : ℕ) (ha : 2661≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤3200
  · exact from_row Erdos142Nroot.rowve40fbf654c (by decide : (131929+1)^432≤2661^647) ha h
  · exact piece196 n (by omega) hb

private theorem piece198 (n : ℕ) (ha : 2572≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2660
  · exact from_row newva0a9ff9138 (by decide : (109331+1)^432≤2572^647) ha h
  · exact piece197 n (by omega) hb

private theorem piece199 (n : ℕ) (ha : 2240≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2571
  · exact from_row seedfringe06f82042 (by decide : (102850+1)^432≤2240^647) ha h
  · exact piece198 n (by omega) hb

private theorem piece200 (n : ℕ) (ha : 1913≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2239
  · exact from_row newvc5f4c201a3 (by decide : (82149+1)^432≤1913^647) ha h
  · exact piece199 n (by omega) hb

private theorem piece201 (n : ℕ) (ha : 1691≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1912
  · exact from_row newv847bb13064 (by decide : (67247+1)^432≤1691^647) ha h
  · exact piece200 n (by omega) hb

private theorem piece202 (n : ℕ) (ha : 1437≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1690
  · exact from_row newvb4860d7425 (by decide : (53219+1)^432≤1437^647) ha h
  · exact piece201 n (by omega) hb

private theorem piece203 (n : ℕ) (ha : 1255≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1436
  · exact from_row newv333e68bbe2 (by decide : (43081+1)^432≤1255^647) ha h
  · exact piece202 n (by omega) hb

private theorem piece204 (n : ℕ) (ha : 1056≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1254
  · exact from_row newv444034d794 (by decide : (33327+1)^432≤1056^647) ha h
  · exact piece203 n (by omega) hb

private theorem piece205 (n : ℕ) (ha : 1041≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1055
  · exact from_row newvd7e0534521 (by decide : (27278+1)^432≤1041^647) ha h
  · exact piece204 n (by omega) hb

private theorem piece206 (n : ℕ) (ha : 898≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1040
  · exact from_row Erdos142Nroot.rowv0e23b0232b (by decide : (26054+1)^432≤898^647) ha h
  · exact piece205 n (by omega) hb

private theorem piece207 (n : ℕ) (ha : 878≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤897
  · exact from_row newvc767adefb7 (by decide : (22077+1)^432≤878^647) ha h
  · exact piece206 n (by omega) hb

private theorem piece208 (n : ℕ) (ha : 760≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤877
  · exact from_row Erdos142Nroot.rowv0bf040b83e (by decide : (20261+1)^432≤760^647) ha h
  · exact piece207 n (by omega) hb

private theorem piece209 (n : ℕ) (ha : 747≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤759
  · exact from_row newv3409123f52 (by decide : (15874+1)^432≤747^647) ha h
  · exact piece208 n (by omega) hb

private theorem piece210 (n : ℕ) (ha : 636≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤746
  · exact from_row newv281ecbb123 (by decide : (15793+1)^432≤636^647) ha h
  · exact piece209 n (by omega) hb

private theorem piece211 (n : ℕ) (ha : 510≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤635
  · exact from_row newv7b6584791a (by decide : (11178+1)^432≤510^647) ha h
  · exact piece210 n (by omega) hb

private theorem piece212 (n : ℕ) (ha : 501≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤509
  · exact from_row newv8fc8c11f1f (by decide : (8657+1)^432≤501^647) ha h
  · exact piece211 n (by omega) hb

private theorem piece213 (n : ℕ) (ha : 416≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤500
  · exact from_row newvbc4a068085 (by decide : (8227+1)^432≤416^647) ha h
  · exact piece212 n (by omega) hb

private theorem piece214 (n : ℕ) (ha : 409≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤415
  · exact from_row newvf3659d0983 (by decide : (6928+1)^432≤409^647) ha h
  · exact piece213 n (by omega) hb

private theorem piece215 (n : ℕ) (ha : 366≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤408
  · exact from_row newv29fd3b847c (by decide : (6895+1)^432≤366^647) ha h
  · exact piece214 n (by omega) hb

private theorem piece216 (n : ℕ) (ha : 315≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤365
  · exact from_row newvd6b2f3bc7d (by decide : (5436+1)^432≤315^647) ha h
  · exact piece215 n (by omega) hb

private theorem piece217 (n : ℕ) (ha : 244≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤314
  · exact from_row newv00b85233f1 (by decide : (3743+1)^432≤244^647) ha h
  · exact piece216 n (by omega) hb

private theorem piece218 (n : ℕ) (ha : 198≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤243
  · exact from_row newv1e4f582a2a (by decide : (2724+1)^432≤198^647) ha h
  · exact piece217 n (by omega) hb

private theorem piece219 (n : ℕ) (ha : 173≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤197
  · exact from_row newv4863152b15 (by decide : (2239+1)^432≤173^647) ha h
  · exact piece218 n (by omega) hb

private theorem piece220 (n : ℕ) (ha : 150≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤172
  · exact from_row newvcc3fcc7f11 (by decide : (1798+1)^432≤150^647) ha h
  · exact piece219 n (by omega) hb

private theorem piece221 (n : ℕ) (ha : 147≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤149
  · exact from_row seed149 (by decide : (1232+1)^432≤147^647) ha h
  · exact piece220 n (by omega) hb

private theorem piece222 (n : ℕ) (ha : 115≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤146
  · exact from_row seed146 (by decide : (1218+1)^432≤115^647) ha h
  · exact piece221 n (by omega) hb

private theorem piece223 (n : ℕ) (ha : 93≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤114
  · exact from_row seed114 (by decide : (863+1)^432≤93^647) ha h
  · exact piece222 n (by omega) hb

private theorem piece224 (n : ℕ) (ha : 91≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤92
  · exact from_row seed92 (by decide : (669+1)^432≤91^647) ha h
  · exact piece223 n (by omega) hb

private theorem piece225 (n : ℕ) (ha : 77≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤90
  · exact from_row seed90 (by decide : (662+1)^432≤77^647) ha h
  · exact piece224 n (by omega) hb

private theorem piece226 (n : ℕ) (ha : 60≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤76
  · exact from_row seed76 (by decide : (456+1)^432≤60^647) ha h
  · exact piece225 n (by omega) hb

private theorem piece227 (n : ℕ) (ha : 48≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤59
  · exact from_row seed59 (by decide : (323+1)^432≤48^647) ha h
  · exact piece226 n (by omega) hb

private theorem piece228 (n : ℕ) (ha : 39≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤47
  · exact from_row seed47 (by decide : (238+1)^432≤39^647) ha h
  · exact piece227 n (by omega) hb

private theorem piece229 (n : ℕ) (ha : 31≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤38
  · exact from_row seed38 (by decide : (164+1)^432≤31^647) ha h
  · exact piece228 n (by omega) hb

private theorem piece230 (n : ℕ) (ha : 24≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤30
  · exact from_row seed30 (by decide : (113+1)^432≤24^647) ha h
  · exact piece229 n (by omega) hb

private theorem piece231 (n : ℕ) (ha : 19≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤23
  · exact from_row seed23 (by decide : (81+1)^432≤19^647) ha h
  · exact piece230 n (by omega) hb

private theorem piece232 (n : ℕ) (ha : 15≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤18
  · exact from_row seed18 (by decide : (53+1)^432≤15^647) ha h
  · exact piece231 n (by omega) hb

private theorem piece233 (n : ℕ) (ha : 11≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤14
  · exact from_row seed14 (by decide : (35+1)^432≤11^647) ha h
  · exact piece232 n (by omega) hb

private theorem piece234 (n : ℕ) (ha : 9≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤10
  · exact from_row seed10 (by decide : (23+1)^432≤9^647) ha h
  · exact piece233 n (by omega) hb

private theorem piece235 (n : ℕ) (ha : 6≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤8
  · exact from_row seed8 (by decide : (13+1)^432≤6^647) ha h
  · exact piece234 n (by omega) hb

private theorem piece236 (n : ℕ) (ha : 5≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤5
  · exact from_row seed5 (by decide : (8+1)^432≤5^647) ha h
  · exact piece235 n (by omega) hb

private theorem piece237 (n : ℕ) (ha : 3≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤4
  · exact from_row seed4 (by decide : (4+1)^432≤3^647) ha h
  · exact piece236 n (by omega) hb

private theorem piece238 (n : ℕ) (ha : 2≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤2
  · exact from_row seed2 (by decide : (1+1)^432≤2^647) ha h
  · exact piece237 n (by omega) hb

private theorem piece239 (n : ℕ) (ha : 1≤n) (hb : n≤3129004479000576) : Bound n := by
  by_cases h : n≤1
  · exact from_row seed1 (by decide : (0+1)^432≤1^647) ha h
  · exact piece238 n (by omega) hb

theorem finite_bound (n : ℕ) (hn : 1≤n) (hi : n≤3129004479000576) : Bound n := piece239 n hn hi
end Erdos142Graded
