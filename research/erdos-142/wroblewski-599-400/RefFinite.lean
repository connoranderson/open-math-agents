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
import RefSphere15

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Graded
open Erdos142Nroot
def Good (n : ℕ) : Prop := n<555337 ∨ 556122<n

def Bound (n : ℕ) : Prop := ∃ w, Pack n w ∧ (w+1)^400≤n^599

private theorem from_row {n k w a : ℕ} (row : Pack k w) (h : (w+1)^400≤a^599) (lo : a≤n) (hi : n≤k) : Bound n :=
  ⟨w,pack_shrink row hi,h.trans (Nat.pow_le_pow_left lo 599)⟩

private theorem piece1 (n : ℕ) (ha : 1725641124093953≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  exact from_row capvf0f8398ab7 (by decide : (64162949396725463867187+1)^400≤1725641124093953^599) ha (by omega)

private theorem piece2 (n : ℕ) (ha : 103178680393729≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1725641124093952
  · exact from_row capv1e2c48217c (by decide : (859132062141145392621+1)^400≤103178680393729^599) ha h
  · exact piece1 n (by unfold Good at hg; omega) hb hg

private theorem piece3 (n : ℕ) (ha : 9938421977089≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤103178680393728
  · exact from_row capvd5a6d68c17 (by decide : (28550681404757148437+1)^400≤9938421977089^599) ha h
  · exact piece2 n (by unfold Good at hg; omega) hb hg

private theorem piece4 (n : ℕ) (ha : 1378043678721≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤9938421977088
  · exact from_row capv8fba4b568f (by decide : (1496511939282226562+1)^400≤1378043678721^599) ha h
  · exact piece3 n (by unfold Good at hg; omega) hb hg

private theorem piece5 (n : ℕ) (ha : 265887275009≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1378043678720
  · exact from_row capv16ed0c5888 (by decide : (127846121209739887+1)^400≤265887275009^599) ha h
  · exact piece4 n (by unfold Good at hg; omega) hb hg

private theorem piece6 (n : ℕ) (ha : 67169169409≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤265887275008
  · exact from_row capv475c99058b (by decide : (16194268573410987+1)^400≤67169169409^599) ha h
  · exact piece5 n (by unfold Good at hg; omega) hb hg

private theorem piece7 (n : ℕ) (ha : 21159268353≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤67169169408
  · exact from_row capvbd5e0d86dd (by decide : (2779530283277761+1)^400≤21159268353^599) ha h
  · exact piece6 n (by unfold Good at hg; omega) hb hg

private theorem piece8 (n : ℕ) (ha : 8375777281≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤21159268352
  · exact from_row capvafb6f00549 (by decide : (656520145103263+1)^400≤8375777281^599) ha h
  · exact piece7 n (by unfold Good at hg; omega) hb hg

private theorem piece9 (n : ℕ) (ha : 3732156417≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤8375777280
  · exact from_row capv2f2cfe6818 (by decide : (205398512593978+1)^400≤3732156417^599) ha h
  · exact piece8 n (by unfold Good at hg; omega) hb hg

private theorem piece10 (n : ℕ) (ha : 1836051457≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3732156416
  · exact from_row capv1b97f1df8c (by decide : (70507261964711+1)^400≤1836051457^599) ha h
  · exact piece9 n (by unfold Good at hg; omega) hb hg

private theorem piece11 (n : ℕ) (ha : 1075094529≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1836051456
  · exact from_row capvb1de1bebcc (by decide : (28544354134924+1)^400≤1075094529^599) ha h
  · exact piece10 n (by unfold Good at hg; omega) hb hg

private theorem piece12 (n : ℕ) (ha : 618164225≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1075094528
  · exact from_row capveb8ed95e76 (by decide : (14135132843220+1)^400≤618164225^599) ha h
  · exact piece11 n (by unfold Good at hg; omega) hb hg

private theorem piece13 (n : ℕ) (ha : 388836353≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤618164224
  · exact from_row capv57f08931f8 (by decide : (6939026367187+1)^400≤388836353^599) ha h
  · exact piece12 n (by unfold Good at hg; omega) hb hg

private theorem piece14 (n : ℕ) (ha : 267024385≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤388836352
  · exact from_row capv9c736e0134 (by decide : (3710908524458+1)^400≤267024385^599) ha h
  · exact piece13 n (by unfold Good at hg; omega) hb hg

private theorem piece15 (n : ℕ) (ha : 181590529≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤267024384
  · exact from_row capve135227f9f (by decide : (2325823242187+1)^400≤181590529^599) ha h
  · exact piece14 n (by unfold Good at hg; omega) hb hg

private theorem piece16 (n : ℕ) (ha : 134266881≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤181590528
  · exact from_row capv2ceba5b27c (by decide : (1456895201593+1)^400≤134266881^599) ha h
  · exact piece15 n (by unfold Good at hg; omega) hb hg

private theorem piece17 (n : ℕ) (ha : 100222977≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤134266880
  · exact from_row capvf6c1ada306 (by decide : (940143839062+1)^400≤100222977^599) ha h
  · exact piece16 n (by unfold Good at hg; omega) hb hg

private theorem piece18 (n : ℕ) (ha : 81773057≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤100222976
  · exact from_row capv04a071c8ef (by decide : (672639567187+1)^400≤81773057^599) ha h
  · exact piece17 n (by unfold Good at hg; omega) hb hg

private theorem piece19 (n : ℕ) (ha : 70687745≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤81773056
  · exact from_row capv1b82568c1d (by decide : (507689081325+1)^400≤70687745^599) ha h
  · exact piece18 n (by unfold Good at hg; omega) hb hg

private theorem piece20 (n : ℕ) (ha : 58752001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤70687744
  · exact from_row capvc13acd82f1 (by decide : (419395328051+1)^400≤58752001^599) ha h
  · exact piece19 n (by unfold Good at hg; omega) hb hg

private theorem piece21 (n : ℕ) (ha : 46836737≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤58752000
  · exact from_row capv9f2d2b61e5 (by decide : (288325195312+1)^400≤46836737^599) ha h
  · exact piece20 n (by unfold Good at hg; omega) hb hg

private theorem piece22 (n : ℕ) (ha : 41322497≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤46836736
  · exact from_row capvf43b33d8c4 (by decide : (236429074965+1)^400≤41322497^599) ha h
  · exact piece21 n (by unfold Good at hg; omega) hb hg

private theorem piece23 (n : ℕ) (ha : 35692545≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤41322496
  · exact from_row Erdos142Nroot.seedRow35 (by decide : (194530684507+1)^400≤35692545^599) ha h
  · exact piece22 n (by unfold Good at hg; omega) hb hg

private theorem piece24 (n : ℕ) (ha : 30052353≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤35692544
  · exact from_row capvd4334d0ab9 (by decide : (155054882812+1)^400≤30052353^599) ha h
  · exact piece23 n (by unfold Good at hg; omega) hb hg

private theorem piece25 (n : ℕ) (ha : 27611137≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤30052352
  · exact from_row capve15d5733b6 (by decide : (127376722807+1)^400≤27611137^599) ha h
  · exact piece24 n (by unfold Good at hg; omega) hb hg

private theorem piece26 (n : ℕ) (ha : 24840705≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤27611136
  · exact from_row Erdos142Nroot.seedRow33 (by decide : (113706914062+1)^400≤24840705^599) ha h
  · exact piece25 n (by unfold Good at hg; omega) hb hg

private theorem piece27 (n : ℕ) (ha : 23623681≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤24840704
  · exact from_row capvfaba64515f (by decide : (100560570637+1)^400≤23623681^599) ha h
  · exact piece26 n (by unfold Good at hg; omega) hb hg

private theorem piece28 (n : ℕ) (ha : 21863425≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤23623680
  · exact from_row Erdos142Nroot.seedRow32 (by decide : (90780986103+1)^400≤21863425^599) ha h
  · exact piece27 n (by unfold Good at hg; omega) hb hg

private theorem piece29 (n : ℕ) (ha : 20418561≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤21863424
  · exact from_row capv883429290a (by decide : (83385070312+1)^400≤20418561^599) ha h
  · exact piece28 n (by unfold Good at hg; omega) hb hg

private theorem piece30 (n : ℕ) (ha : 18776065≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤20418560
  · exact from_row weakv72b4467563 (by decide : (74275352266+1)^400≤18776065^599) ha h
  · exact piece29 n (by unfold Good at hg; omega) hb hg

private theorem piece31 (n : ℕ) (ha : 16883713≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤18776064
  · exact from_row weakv6f4df2d711 (by decide : (65272279264+1)^400≤16883713^599) ha h
  · exact piece30 n (by unfold Good at hg; omega) hb hg

private theorem piece32 (n : ℕ) (ha : 15822849≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤16883712
  · exact from_row weakva44236f481 (by decide : (56269206262+1)^400≤15822849^599) ha h
  · exact piece31 n (by unfold Good at hg; omega) hb hg

private theorem piece33 (n : ℕ) (ha : 14387201≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤15822848
  · exact from_row weakv11410099d8 (by decide : (51767669761+1)^400≤14387201^599) ha h
  · exact piece32 n (by unfold Good at hg; omega) hb hg

private theorem piece34 (n : ℕ) (ha : 13132033≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤14387200
  · exact from_row weakv826b8a8f42 (by decide : (45583838437+1)^400≤13132033^599) ha h
  · exact piece33 n (by unfold Good at hg; omega) hb hg

private theorem piece35 (n : ℕ) (ha : 12435457≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤13132032
  · exact from_row weakv70b4f2f929 (by decide : (40244753812+1)^400≤12435457^599) ha h
  · exact piece34 n (by unfold Good at hg; omega) hb hg

private theorem piece36 (n : ℕ) (ha : 11983873≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤12435456
  · exact from_row weakv3bb59ad07d (by decide : (38263060258+1)^400≤11983873^599) ha h
  · exact piece35 n (by unfold Good at hg; omega) hb hg

private theorem piece37 (n : ℕ) (ha : 10982401≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤11983872
  · exact from_row weakv03a30764ae (by decide : (33761523757+1)^400≤10982401^599) ha h
  · exact piece36 n (by unfold Good at hg; omega) hb hg

private theorem piece38 (n : ℕ) (ha : 10518529≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤10982400
  · exact from_row weakva1635876b6 (by decide : (31072777312+1)^400≤10518529^599) ha h
  · exact piece37 n (by unfold Good at hg; omega) hb hg

private theorem piece39 (n : ℕ) (ha : 10102249≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤10518528
  · exact from_row weakv00f83bcafd (by decide : (30166865437+1)^400≤10102249^599) ha h
  · exact piece38 n (by unfold Good at hg; omega) hb hg

private theorem piece40 (n : ℕ) (ha : 9348669≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤10102248
  · exact from_row newvb17b22ed6a (by decide : (26923912420+1)^400≤9348669^599) ha h
  · exact piece39 n (by unfold Good at hg; omega) hb hg

private theorem piece41 (n : ℕ) (ha : 8900609≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤9348668
  · exact from_row newvfc4f2887b4 (by decide : (25434856280+1)^400≤8900609^599) ha h
  · exact piece40 n (by unfold Good at hg; omega) hb hg

private theorem piece42 (n : ℕ) (ha : 8551937≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤8900608
  · exact from_row weakv74426967a2 (by decide : (22786703362+1)^400≤8551937^599) ha h
  · exact piece41 n (by unfold Good at hg; omega) hb hg

private theorem piece43 (n : ℕ) (ha : 8000001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤8551936
  · exact from_row weakve5a71a0b75 (by decide : (21484606027+1)^400≤8000001^599) ha h
  · exact piece42 n (by unfold Good at hg; omega) hb hg

private theorem piece44 (n : ℕ) (ha : 7552001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤8000000
  · exact from_row newv1f55810604 (by decide : (19876499429+1)^400≤7552001^599) ha h
  · exact piece43 n (by unfold Good at hg; omega) hb hg

private theorem piece45 (n : ℕ) (ha : 7286785≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤7552000
  · exact from_row newvb3814cad53 (by decide : (18857452554+1)^400≤7286785^599) ha h
  · exact piece44 n (by unfold Good at hg; omega) hb hg

private theorem piece46 (n : ℕ) (ha : 6777857≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤7286784
  · exact from_row weakvf979086773 (by decide : (16710249132+1)^400≤6777857^599) ha h
  · exact piece45 n (by unfold Good at hg; omega) hb hg

private theorem piece47 (n : ℕ) (ha : 6204417≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤6777856
  · exact from_row weakvb2959e9535 (by decide : (14800506374+1)^400≤6204417^599) ha h
  · exact piece46 n (by unfold Good at hg; omega) hb hg

private theorem piece48 (n : ℕ) (ha : 5859841≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤6204416
  · exact from_row weakvba7506795d (by decide : (12890763616+1)^400≤5859841^599) ha h
  · exact piece47 n (by unfold Good at hg; omega) hb hg

private theorem piece49 (n : ℕ) (ha : 5515265≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤5859840
  · exact from_row weakva0f08e02d4 (by decide : (11935892237+1)^400≤5515265^599) ha h
  · exact piece48 n (by unfold Good at hg; omega) hb hg

private theorem piece50 (n : ℕ) (ha : 5146113≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤5515264
  · exact from_row weakvb103e0725f (by decide : (10981020858+1)^400≤5146113^599) ha h
  · exact piece49 n (by unfold Good at hg; omega) hb hg

private theorem piece51 (n : ℕ) (ha : 4864001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤5146112
  · exact from_row weakv18f0d0038f (by decide : (10026149479+1)^400≤4864001^599) ha h
  · exact piece50 n (by unfold Good at hg; omega) hb hg

private theorem piece52 (n : ℕ) (ha : 4608001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤4864000
  · exact from_row newv32773b6ea1 (by decide : (9498858804+1)^400≤4608001^599) ha h
  · exact piece51 n (by unfold Good at hg; omega) hb hg

private theorem piece53 (n : ℕ) (ha : 4373505≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤4608000
  · exact from_row newvd42a3613e5 (by decide : (8791765054+1)^400≤4373505^599) ha h
  · exact piece52 n (by unfold Good at hg; omega) hb hg

private theorem piece54 (n : ℕ) (ha : 4032001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤4373504
  · exact from_row weakv7f6900995c (by decide : (7772723887+1)^400≤4032001^599) ha h
  · exact piece53 n (by unfold Good at hg; omega) hb hg

private theorem piece55 (n : ℕ) (ha : 3872257≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤4032000
  · exact from_row Erdos142Nroot.rowve2f1615522 (by decide : (7273593179+1)^400≤3872257^599) ha h
  · exact piece54 n (by unfold Good at hg; omega) hb hg

private theorem piece56 (n : ℕ) (ha : 3697153≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3872256
  · exact from_row weakvcf9ffce907 (by decide : (6576920212+1)^400≤3697153^599) ha h
  · exact piece55 n (by unfold Good at hg; omega) hb hg

private theorem piece57 (n : ℕ) (ha : 3595009≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3697152
  · exact from_row weakv5de7b418d4 (by decide : (6284612647+1)^400≤3595009^599) ha h
  · exact piece56 n (by unfold Good at hg; omega) hb hg

private theorem piece58 (n : ℕ) (ha : 3392001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3595008
  · exact from_row weakvdb2b12e62e (by decide : (5992305082+1)^400≤3392001^599) ha h
  · exact piece57 n (by unfold Good at hg; omega) hb hg

private theorem piece59 (n : ℕ) (ha : 3255809≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3392000
  · exact from_row Erdos142Nroot.rowv961b580da2 (by decide : (5651436929+1)^400≤3255809^599) ha h
  · exact piece58 n (by unfold Good at hg; omega) hb hg

private theorem piece60 (n : ℕ) (ha : 3132161≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3255808
  · exact from_row weakv727fe9f253 (by decide : (5115382387+1)^400≤3132161^599) ha h
  · exact piece59 n (by unfold Good at hg; omega) hb hg

private theorem piece61 (n : ℕ) (ha : 2980353≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3132160
  · exact from_row weakv525aa51424 (by decide : (4823074822+1)^400≤2980353^599) ha h
  · exact piece60 n (by unfold Good at hg; omega) hb hg

private theorem piece62 (n : ℕ) (ha : 2764801≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2980352
  · exact from_row weakv8e4df1b4eb (by decide : (4356914062+1)^400≤2764801^599) ha h
  · exact piece61 n (by unfold Good at hg; omega) hb hg

private theorem piece63 (n : ℕ) (ha : 2653697≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2764800
  · exact from_row Erdos142Nroot.rowvda3b28b7c2 (by decide : (4042343270+1)^400≤2653697^599) ha h
  · exact piece62 n (by unfold Good at hg; omega) hb hg

private theorem piece64 (n : ℕ) (ha : 2481665≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2653696
  · exact from_row weakva5af20f8e3 (by decide : (3751280417+1)^400≤2481665^599) ha h
  · exact piece63 n (by unfold Good at hg; omega) hb hg

private theorem piece65 (n : ℕ) (ha : 2364929≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2481664
  · exact from_row weakvb938000ea6 (by decide : (3322562655+1)^400≤2364929^599) ha h
  · exact piece64 n (by unfold Good at hg; omega) hb hg

private theorem piece66 (n : ℕ) (ha : 2248193≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2364928
  · exact from_row weakva5cf2e7ff8 (by decide : (3108203774+1)^400≤2248193^599) ha h
  · exact piece65 n (by unfold Good at hg; omega) hb hg

private theorem piece67 (n : ℕ) (ha : 2126337≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2248192
  · exact from_row weakv8320dcc9ad (by decide : (2893844893+1)^400≤2126337^599) ha h
  · exact piece66 n (by unfold Good at hg; omega) hb hg

private theorem piece68 (n : ℕ) (ha : 2048001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2126336
  · exact from_row weakv6c2bfc0581 (by decide : (2679486012+1)^400≤2048001^599) ha h
  · exact piece67 n (by unfold Good at hg; omega) hb hg

private theorem piece69 (n : ℕ) (ha : 1920001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2048000
  · exact from_row Erdos142Nroot.rowv4e09b08fb2 (by decide : (2531905679+1)^400≤1920001^599) ha h
  · exact piece68 n (by unfold Good at hg; omega) hb hg

private theorem piece70 (n : ℕ) (ha : 1861121≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1920000
  · exact from_row Erdos142Nroot.rowva6c7b2f3a2 (by decide : (2365530679+1)^400≤1861121^599) ha h
  · exact piece69 n (by unfold Good at hg; omega) hb hg

private theorem piece71 (n : ℕ) (ha : 1792001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1861120
  · exact from_row weakvad782bcd18 (by decide : (2250768250+1)^400≤1792001^599) ha h
  · exact piece70 n (by unfold Good at hg; omega) hb hg

private theorem piece72 (n : ℕ) (ha : 1751676≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1792000
  · exact from_row Erdos142Nroot.rowvc572fb6ee2 (by decide : (2157561929+1)^400≤1751676^599) ha h
  · exact piece71 n (by unfold Good at hg; omega) hb hg

private theorem piece73 (n : ℕ) (ha : 1706207≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1751675
  · exact from_row newv01e1be9e7a (by decide : (2146126853+1)^400≤1706207^599) ha h
  · exact piece72 n (by unfold Good at hg; omega) hb hg

private theorem piece74 (n : ℕ) (ha : 1664001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1706206
  · exact from_row newva9261e139f (by decide : (2068209012+1)^400≤1664001^599) ha h
  · exact piece73 n (by unfold Good at hg; omega) hb hg

private theorem piece75 (n : ℕ) (ha : 1648511≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1664000
  · exact from_row Erdos142Nroot.rowv343677eeae (by decide : (1970390054+1)^400≤1648511^599) ha h
  · exact piece74 n (by unfold Good at hg; omega) hb hg

private theorem piece76 (n : ℕ) (ha : 1609375≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1648510
  · exact from_row newv0aa8ceb97c (by decide : (1965506808+1)^400≤1609375^599) ha h
  · exact piece75 n (by unfold Good at hg; omega) hb hg

private theorem piece77 (n : ℕ) (ha : 1601716≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1609374
  · exact from_row newvc4df734f55 (by decide : (1955862752+1)^400≤1601716^599) ha h
  · exact piece76 n (by unfold Good at hg; omega) hb hg

private theorem piece78 (n : ℕ) (ha : 1601165≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1601715
  · exact from_row newv4743a9f5e3 (by decide : (1954982878+1)^400≤1601165^599) ha h
  · exact piece77 n (by unfold Good at hg; omega) hb hg

private theorem piece79 (n : ℕ) (ha : 1601143≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1601164
  · exact from_row newv67a3d133ff (by decide : (1954942830+1)^400≤1601143^599) ha h
  · exact piece78 n (by unfold Good at hg; omega) hb hg

private theorem piece80 (n : ℕ) (ha : 1592458≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1601142
  · exact from_row newvdaebf97135 (by decide : (1925448898+1)^400≤1592458^599) ha h
  · exact piece79 n (by unfold Good at hg; omega) hb hg

private theorem piece81 (n : ℕ) (ha : 1566977≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1592457
  · exact from_row newvf881bbd33e (by decide : (1857588777+1)^400≤1566977^599) ha h
  · exact piece80 n (by unfold Good at hg; omega) hb hg

private theorem piece82 (n : ℕ) (ha : 1536001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1566976
  · exact from_row weakvffa27a39f3 (by decide : (1822050488+1)^400≤1536001^599) ha h
  · exact piece81 n (by unfold Good at hg; omega) hb hg

private theorem piece83 (n : ℕ) (ha : 1517891≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1536000
  · exact from_row Erdos142Nroot.rowvc1cda936ed (by decide : (1741624429+1)^400≤1517891^599) ha h
  · exact piece82 n (by unfold Good at hg; omega) hb hg

private theorem piece84 (n : ℕ) (ha : 1479842≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1517890
  · exact from_row newveb98cc20a7 (by decide : (1736158911+1)^400≤1479842^599) ha h
  · exact piece83 n (by unfold Good at hg; omega) hb hg

private theorem piece85 (n : ℕ) (ha : 1475841≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1479841
  · exact from_row newvafd0b2bce2 (by decide : (1727023650+1)^400≤1475841^599) ha h
  · exact piece84 n (by unfold Good at hg; omega) hb hg

private theorem piece86 (n : ℕ) (ha : 1472001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1475840
  · exact from_row weakvad04a1218a (by decide : (1705127462+1)^400≤1472001^599) ha h
  · exact piece85 n (by unfold Good at hg; omega) hb hg

private theorem piece87 (n : ℕ) (ha : 1458516≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1472000
  · exact from_row Erdos142Nroot.rowv32c4db8183 (by decide : (1700030679+1)^400≤1458516^599) ha h
  · exact piece86 n (by unfold Good at hg; omega) hb hg

private theorem piece88 (n : ℕ) (ha : 1453659≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1458515
  · exact from_row newva9e9b26870 (by decide : (1678827053+1)^400≤1453659^599) ha h
  · exact piece87 n (by unfold Good at hg; omega) hb hg

private theorem piece89 (n : ℕ) (ha : 1444521≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1453658
  · exact from_row newv6dbbcd94aa (by decide : (1674818282+1)^400≤1444521^599) ha h
  · exact piece88 n (by unfold Good at hg; omega) hb hg

private theorem piece90 (n : ℕ) (ha : 1442689≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1444520
  · exact from_row newvcd70f5f594 (by decide : (1671735929+1)^400≤1442689^599) ha h
  · exact piece89 n (by unfold Good at hg; omega) hb hg

private theorem piece91 (n : ℕ) (ha : 1437313≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1442688
  · exact from_row sparsevb9e3aac845 (by decide : (1646665949+1)^400≤1437313^599) ha h
  · exact piece90 n (by unfold Good at hg; omega) hb hg

private theorem piece92 (n : ℕ) (ha : 1421185≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1437312
  · exact from_row sparsevb85e9628d7 (by decide : (1627178778+1)^400≤1421185^599) ha h
  · exact piece91 n (by unfold Good at hg; omega) hb hg

private theorem piece93 (n : ℕ) (ha : 1408001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1421184
  · exact from_row sparsev832aa64c67 (by decide : (1607691607+1)^400≤1408001^599) ha h
  · exact piece92 n (by unfold Good at hg; omega) hb hg

private theorem piece94 (n : ℕ) (ha : 1382401≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1408000
  · exact from_row Erdos142Nroot.rowvd682ba58b9 (by decide : (1533655679+1)^400≤1382401^599) ha h
  · exact piece93 n (by unfold Good at hg; omega) hb hg

private theorem piece95 (n : ℕ) (ha : 1313281≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1382400
  · exact from_row newv3169df3fb0 (by decide : (1395392645+1)^400≤1313281^599) ha h
  · exact piece94 n (by unfold Good at hg; omega) hb hg

private theorem piece96 (n : ℕ) (ha : 1244161≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1313280
  · exact from_row newv1da42a311f (by decide : (1334432570+1)^400≤1244161^599) ha h
  · exact piece95 n (by unfold Good at hg; omega) hb hg

private theorem piece97 (n : ℕ) (ha : 1216001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1244160
  · exact from_row newv27cbd5e0d6 (by decide : (1291653570+1)^400≤1216001^599) ha h
  · exact piece96 n (by unfold Good at hg; omega) hb hg

private theorem piece98 (n : ℕ) (ha : 1183474≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1216000
  · exact from_row newv06e925660d (by decide : (1200905679+1)^400≤1183474^599) ha h
  · exact piece97 n (by unfold Good at hg; omega) hb hg

private theorem piece99 (n : ℕ) (ha : 1152001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1183473
  · exact from_row newv4f637a37af (by decide : (1192262114+1)^400≤1152001^599) ha h
  · exact piece98 n (by unfold Good at hg; omega) hb hg

private theorem piece100 (n : ℕ) (ha : 1123999≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1152000
  · exact from_row newv2483e952a2 (by decide : (1117718179+1)^400≤1123999^599) ha h
  · exact piece99 n (by unfold Good at hg; omega) hb hg

private theorem piece101 (n : ℕ) (ha : 1097074≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1123998
  · exact from_row Erdos142Nroot.rowv62462da9c0 (by decide : (1109821819+1)^400≤1097074^599) ha h
  · exact piece100 n (by unfold Good at hg; omega) hb hg

private theorem piece102 (n : ℕ) (ha : 1095512≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1097073
  · exact from_row newvdca76c68de (by decide : (1103175864+1)^400≤1095512^599) ha h
  · exact piece101 n (by unfold Good at hg; omega) hb hg

private theorem piece103 (n : ℕ) (ha : 1092634≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1095511
  · exact from_row newv6e6acb6775 (by decide : (1103102140+1)^400≤1092634^599) ha h
  · exact piece102 n (by unfold Good at hg; omega) hb hg

private theorem piece104 (n : ℕ) (ha : 1092313≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1092633
  · exact from_row newvc933fd901b (by decide : (1102511189+1)^400≤1092313^599) ha h
  · exact piece103 n (by unfold Good at hg; omega) hb hg

private theorem piece105 (n : ℕ) (ha : 1088641≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1092312
  · exact from_row newv68e4036b0c (by decide : (1096612182+1)^400≤1088641^599) ha h
  · exact piece104 n (by unfold Good at hg; omega) hb hg

private theorem piece106 (n : ℕ) (ha : 1088001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1088640
  · exact from_row newv1e0d8228c2 (by decide : (1093800695+1)^400≤1088001^599) ha h
  · exact piece105 n (by unfold Good at hg; omega) hb hg

private theorem piece107 (n : ℕ) (ha : 1080001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1088000
  · exact from_row newvd187ae9d4b (by decide : (1055327554+1)^400≤1080001^599) ha h
  · exact piece106 n (by unfold Good at hg; omega) hb hg

private theorem piece108 (n : ℕ) (ha : 1045441≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1080000
  · exact from_row newv39e60b89df (by decide : (1022145870+1)^400≤1045441^599) ha h
  · exact piece107 n (by unfold Good at hg; omega) hb hg

private theorem piece109 (n : ℕ) (ha : 1024001≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1045440
  · exact from_row newvdea9a7a9b9 (by decide : (994339520+1)^400≤1024001^599) ha h
  · exact piece108 n (by unfold Good at hg; omega) hb hg

private theorem piece110 (n : ℕ) (ha : 917071≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1024000
  · exact from_row newv72b9072d13 (by decide : (847358804+1)^400≤917071^599) ha h
  · exact piece109 n (by unfold Good at hg; omega) hb hg

private theorem piece111 (n : ℕ) (ha : 893534≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤917070
  · exact from_row newv03050d1b9b (by decide : (815015708+1)^400≤893534^599) ha h
  · exact piece110 n (by unfold Good at hg; omega) hb hg

private theorem piece112 (n : ℕ) (ha : 839173≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤893533
  · exact from_row Erdos142Nroot.rowvb32a076a8b (by decide : (742963422+1)^400≤839173^599) ha h
  · exact piece111 n (by unfold Good at hg; omega) hb hg

private theorem piece113 (n : ℕ) (ha : 828416≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤839172
  · exact from_row newvca06503ce6 (by decide : (728747293+1)^400≤828416^599) ha h
  · exact piece112 n (by unfold Good at hg; omega) hb hg

private theorem piece114 (n : ℕ) (ha : 790860≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤828415
  · exact from_row newv3fd75e8822 (by decide : (659412928+1)^400≤790860^599) ha h
  · exact piece113 n (by unfold Good at hg; omega) hb hg

private theorem piece115 (n : ℕ) (ha : 752898≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤790859
  · exact from_row newv72f68077e8 (by decide : (620061285+1)^400≤752898^599) ha h
  · exact piece114 n (by unfold Good at hg; omega) hb hg

private theorem piece116 (n : ℕ) (ha : 729174≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤752897
  · exact from_row newv5d7c89fb77 (by decide : (601246327+1)^400≤729174^599) ha h
  · exact piece115 n (by unfold Good at hg; omega) hb hg

private theorem piece117 (n : ℕ) (ha : 720044≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤729173
  · exact from_row newvf5bc6d5540 (by decide : (563972247+1)^400≤720044^599) ha h
  · exact piece116 n (by unfold Good at hg; omega) hb hg

private theorem piece118 (n : ℕ) (ha : 693615≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤720043
  · exact from_row Erdos142Nroot.rowv3f4fb5f27f (by decide : (558566528+1)^400≤693615^599) ha h
  · exact piece117 n (by unfold Good at hg; omega) hb hg

private theorem piece119 (n : ℕ) (ha : 678240≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤693614
  · exact from_row newv5446f262b5 (by decide : (532653602+1)^400≤678240^599) ha h
  · exact piece118 n (by unfold Good at hg; omega) hb hg

private theorem piece120 (n : ℕ) (ha : 653278≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤678239
  · exact from_row Erdos142Nroot.rowv33c2108ec1 (by decide : (507284776+1)^400≤653278^599) ha h
  · exact piece119 n (by unfold Good at hg; omega) hb hg

private theorem piece121 (n : ℕ) (ha : 636065≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤653277
  · exact from_row newv115bc92917 (by decide : (488136896+1)^400≤636065^599) ha h
  · exact piece120 n (by unfold Good at hg; omega) hb hg

private theorem piece122 (n : ℕ) (ha : 621802≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤636064
  · exact from_row Erdos142Nroot.rowv550e41f6e2 (by decide : (474234652+1)^400≤621802^599) ha h
  · exact piece121 n (by unfold Good at hg; omega) hb hg

private theorem piece123 (n : ℕ) (ha : 608129≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤621801
  · exact from_row newv2bb39ba2d1 (by decide : (452094494+1)^400≤608129^599) ha h
  · exact piece122 n (by unfold Good at hg; omega) hb hg

private theorem piece124 (n : ℕ) (ha : 595100≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤608128
  · exact from_row Erdos142Nroot.rowv51aec49f2a (by decide : (444066596+1)^400≤595100^599) ha h
  · exact piece123 n (by unfold Good at hg; omega) hb hg

private theorem piece125 (n : ℕ) (ha : 587842≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤595099
  · exact from_row newv9a909d6619 (by decide : (435980362+1)^400≤587842^599) ha h
  · exact piece124 n (by unfold Good at hg; omega) hb hg

private theorem piece126 (n : ℕ) (ha : 582057≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤587841
  · exact from_row newv4fd7fe9889 (by decide : (412606975+1)^400≤582057^599) ha h
  · exact piece125 n (by unfold Good at hg; omega) hb hg

private theorem piece127 (n : ℕ) (ha : 564701≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤582056
  · exact from_row Erdos142Nroot.rowv1de5ab5689 (by decide : (410532985+1)^400≤564701^599) ha h
  · exact piece126 n (by unfold Good at hg; omega) hb hg

private theorem piece128 (n : ℕ) (ha : 558502≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤564700
  · exact from_row newv68683e9817 (by decide : (403802665+1)^400≤558502^599) ha h
  · exact piece127 n (by unfold Good at hg; omega) hb hg

private theorem piece129 (n : ℕ) (ha : 556856≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤558501
  · exact from_row newvcafb4900ad (by decide : (402021326+1)^400≤556856^599) ha h
  · exact piece128 n (by unfold Good at hg; omega) hb hg

private theorem piece130 (n : ℕ) (ha : 556156≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤556855
  · exact from_row newv4b76bfbc63 (by decide : (401265114+1)^400≤556156^599) ha h
  · exact piece129 n (by unfold Good at hg; omega) hb hg

private theorem piece131 (n : ℕ) (ha : 556124≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤556155
  · exact from_row newva01e4ed309 (by decide : (401230128+1)^400≤556124^599) ha h
  · exact piece130 n (by unfold Good at hg; omega) hb hg

private theorem piece132 (n : ℕ) (ha : 556123≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤556123
  · exact from_row newv11b1edbef3 (by decide : (401229953+1)^400≤556123^599) ha h
  · exact piece131 n (by unfold Good at hg; omega) hb hg

private theorem piece133 (n : ℕ) (ha : 555121≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤555336
  · exact from_row newv6804cea329 (by decide : (399987279+1)^400≤555121^599) ha h
  · exact piece132 n (by unfold Good at hg; omega) hb hg

private theorem piece134 (n : ℕ) (ha : 554473≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤555120
  · exact from_row newve1b5b211a1 (by decide : (398902248+1)^400≤554473^599) ha h
  · exact piece133 n (by unfold Good at hg; omega) hb hg

private theorem piece135 (n : ℕ) (ha : 552373≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤554472
  · exact from_row newv4d8a1edb37 (by decide : (395709379+1)^400≤552373^599) ha h
  · exact piece134 n (by unfold Good at hg; omega) hb hg

private theorem piece136 (n : ℕ) (ha : 545722≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤552372
  · exact from_row Erdos142Nroot.rowvfb6ce51719 (by decide : (390044047+1)^400≤545722^599) ha h
  · exact piece135 n (by unfold Good at hg; omega) hb hg

private theorem piece137 (n : ℕ) (ha : 545083≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤545721
  · exact from_row newv7f3ea49220 (by decide : (389360346+1)^400≤545083^599) ha h
  · exact piece136 n (by unfold Good at hg; omega) hb hg

private theorem piece138 (n : ℕ) (ha : 545035≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤545082
  · exact from_row newv0b9b4f6ce9 (by decide : (389309945+1)^400≤545035^599) ha h
  · exact piece137 n (by unfold Good at hg; omega) hb hg

private theorem piece139 (n : ℕ) (ha : 536770≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤545034
  · exact from_row newv6474f32b92 (by decide : (380501993+1)^400≤536770^599) ha h
  · exact piece138 n (by unfold Good at hg; omega) hb hg

private theorem piece140 (n : ℕ) (ha : 522724≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤536769
  · exact from_row newv68e306b8cf (by decide : (361968686+1)^400≤522724^599) ha h
  · exact piece139 n (by unfold Good at hg; omega) hb hg

private theorem piece141 (n : ℕ) (ha : 511200≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤522723
  · exact from_row newv739388a2f4 (by decide : (353615903+1)^400≤511200^599) ha h
  · exact piece140 n (by unfold Good at hg; omega) hb hg

private theorem piece142 (n : ℕ) (ha : 451714≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤511199
  · exact from_row newv0e4402eab7 (by decide : (285811824+1)^400≤451714^599) ha h
  · exact piece141 n (by unfold Good at hg; omega) hb hg

private theorem piece143 (n : ℕ) (ha : 432528≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤451713
  · exact from_row newv94c5fc8485 (by decide : (270599339+1)^400≤432528^599) ha h
  · exact piece142 n (by unfold Good at hg; omega) hb hg

private theorem piece144 (n : ℕ) (ha : 416742≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤432527
  · exact from_row Erdos142Nroot.rowv0196279168 (by decide : (260164318+1)^400≤416742^599) ha h
  · exact piece143 n (by unfold Good at hg; omega) hb hg

private theorem piece145 (n : ℕ) (ha : 407536≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤416741
  · exact from_row newv6cb0f77c59 (by decide : (247770972+1)^400≤407536^599) ha h
  · exact piece144 n (by unfold Good at hg; omega) hb hg

private theorem piece146 (n : ℕ) (ha : 394491≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤407535
  · exact from_row Erdos142Nroot.rowv15e6162d34 (by decide : (239918853+1)^400≤394491^599) ha h
  · exact piece145 n (by unfold Good at hg; omega) hb hg

private theorem piece147 (n : ℕ) (ha : 363852≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤394490
  · exact from_row newvb345092fe1 (by decide : (208298786+1)^400≤363852^599) ha h
  · exact piece146 n (by unfold Good at hg; omega) hb hg

private theorem piece148 (n : ℕ) (ha : 351630≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤363851
  · exact from_row newv267a4f0dc3 (by decide : (192335588+1)^400≤351630^599) ha h
  · exact piece147 n (by unfold Good at hg; omega) hb hg

private theorem piece149 (n : ℕ) (ha : 332899≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤351629
  · exact from_row newv0c7ccdd5d8 (by decide : (185698007+1)^400≤332899^599) ha h
  · exact piece148 n (by unfold Good at hg; omega) hb hg

private theorem piece150 (n : ℕ) (ha : 324444≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤332898
  · exact from_row newv2141473ec6 (by decide : (178551532+1)^400≤324444^599) ha h
  · exact piece149 n (by unfold Good at hg; omega) hb hg

private theorem piece151 (n : ℕ) (ha : 318114≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤324443
  · exact from_row Erdos142Nroot.rowv48d20af105 (by decide : (173826678+1)^400≤318114^599) ha h
  · exact piece150 n (by unfold Good at hg; omega) hb hg

private theorem piece152 (n : ℕ) (ha : 314226≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤318113
  · exact from_row newv539d065db3 (by decide : (170655264+1)^400≤314226^599) ha h
  · exact piece151 n (by unfold Good at hg; omega) hb hg

private theorem piece153 (n : ℕ) (ha : 312608≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤314225
  · exact from_row newvc8d7bb4a53 (by decide : (169340992+1)^400≤312608^599) ha h
  · exact piece152 n (by unfold Good at hg; omega) hb hg

private theorem piece154 (n : ℕ) (ha : 311467≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤312607
  · exact from_row newv22dc4b2c79 (by decide : (168206518+1)^400≤311467^599) ha h
  · exact piece153 n (by unfold Good at hg; omega) hb hg

private theorem piece155 (n : ℕ) (ha : 309699≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤311466
  · exact from_row Erdos142Nroot.rowvd03080c416 (by decide : (166986718+1)^400≤309699^599) ha h
  · exact piece154 n (by unfold Good at hg; omega) hb hg

private theorem piece156 (n : ℕ) (ha : 303242≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤309698
  · exact from_row newv0f8bfbea1b (by decide : (154067182+1)^400≤303242^599) ha h
  · exact piece155 n (by unfold Good at hg; omega) hb hg

private theorem piece157 (n : ℕ) (ha : 291493≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤303241
  · exact from_row Erdos142Nroot.rowvc94bf48ce2 (by decide : (152503175+1)^400≤291493^599) ha h
  · exact piece156 n (by unfold Good at hg; omega) hb hg

private theorem piece158 (n : ℕ) (ha : 287846≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤291492
  · exact from_row newvda6414f53a (by decide : (141844768+1)^400≤287846^599) ha h
  · exact piece157 n (by unfold Good at hg; omega) hb hg

private theorem piece159 (n : ℕ) (ha : 275957≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤287845
  · exact from_row newv997b25782a (by decide : (140335536+1)^400≤275957^599) ha h
  · exact piece158 n (by unfold Good at hg; omega) hb hg

private theorem piece160 (n : ℕ) (ha : 266126≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤275956
  · exact from_row newv15f6958ec8 (by decide : (130162667+1)^400≤266126^599) ha h
  · exact piece159 n (by unfold Good at hg; omega) hb hg

private theorem piece161 (n : ℕ) (ha : 255936≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤266125
  · exact from_row newvba662025f0 (by decide : (123809961+1)^400≤255936^599) ha h
  · exact piece160 n (by unfold Good at hg; omega) hb hg

private theorem piece162 (n : ℕ) (ha : 217949≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤255935
  · exact from_row Erdos142Nroot.rowva5a9fa6329 (by decide : (98669778+1)^400≤217949^599) ha h
  · exact piece161 n (by unfold Good at hg; omega) hb hg

private theorem piece163 (n : ℕ) (ha : 204736≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤217948
  · exact from_row newvd6e52ce9d7 (by decide : (89019005+1)^400≤204736^599) ha h
  · exact piece162 n (by unfold Good at hg; omega) hb hg

private theorem piece164 (n : ℕ) (ha : 199783≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤204735
  · exact from_row newv9f12f8b340 (by decide : (82561653+1)^400≤199783^599) ha h
  · exact piece163 n (by unfold Good at hg; omega) hb hg

private theorem piece165 (n : ℕ) (ha : 178360≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤199782
  · exact from_row newv244835ef15 (by decide : (72270923+1)^400≤178360^599) ha h
  · exact piece164 n (by unfold Good at hg; omega) hb hg

private theorem piece166 (n : ℕ) (ha : 174093≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤178359
  · exact from_row newv80c317d8f6 (by decide : (64531699+1)^400≤174093^599) ha h
  · exact piece165 n (by unfold Good at hg; omega) hb hg

private theorem piece167 (n : ℕ) (ha : 161467≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤174092
  · exact from_row newv722a58a3c6 (by decide : (62965143+1)^400≤161467^599) ha h
  · exact piece166 n (by unfold Good at hg; omega) hb hg

private theorem piece168 (n : ℕ) (ha : 155140≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤161466
  · exact from_row newv0388e6ae9b (by decide : (57828768+1)^400≤155140^599) ha h
  · exact piece167 n (by unfold Good at hg; omega) hb hg

private theorem piece169 (n : ℕ) (ha : 148665≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤155139
  · exact from_row Erdos142Nroot.rowvef0b18249b (by decide : (55639185+1)^400≤148665^599) ha h
  · exact piece168 n (by unfold Good at hg; omega) hb hg

private theorem piece170 (n : ℕ) (ha : 140787≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤148664
  · exact from_row newvbe0d2fc524 (by decide : (51098132+1)^400≤140787^599) ha h
  · exact piece169 n (by unfold Good at hg; omega) hb hg

private theorem piece171 (n : ℕ) (ha : 137427≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤140786
  · exact from_row newv0b72d69999 (by decide : (47957643+1)^400≤137427^599) ha h
  · exact piece170 n (by unfold Good at hg; omega) hb hg

private theorem piece172 (n : ℕ) (ha : 128340≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤137426
  · exact from_row newv5d0efd9226 (by decide : (43502859+1)^400≤128340^599) ha h
  · exact piece171 n (by unfold Good at hg; omega) hb hg

private theorem piece173 (n : ℕ) (ha : 123406≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤128339
  · exact from_row newveab8f01375 (by decide : (41450835+1)^400≤123406^599) ha h
  · exact piece172 n (by unfold Good at hg; omega) hb hg

private theorem piece174 (n : ℕ) (ha : 110067≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤123405
  · exact from_row Erdos142Nroot.rowvaf5f00e3f0 (by decide : (35471436+1)^400≤110067^599) ha h
  · exact piece173 n (by unfold Good at hg; omega) hb hg

private theorem piece175 (n : ℕ) (ha : 101166≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤110066
  · exact from_row newv409de6db40 (by decide : (30819918+1)^400≤101166^599) ha h
  · exact piece174 n (by unfold Good at hg; omega) hb hg

private theorem piece176 (n : ℕ) (ha : 98857≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤101165
  · exact from_row newv81648bb40c (by decide : (27537411+1)^400≤98857^599) ha h
  · exact piece175 n (by unfold Good at hg; omega) hb hg

private theorem piece177 (n : ℕ) (ha : 88995≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤98856
  · exact from_row newv1758467321 (by decide : (25752985+1)^400≤88995^599) ha h
  · exact piece176 n (by unfold Good at hg; omega) hb hg

private theorem piece178 (n : ℕ) (ha : 86329≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤88994
  · exact from_row newve45dc13286 (by decide : (22568593+1)^400≤86329^599) ha h
  · exact piece177 n (by unfold Good at hg; omega) hb hg

private theorem piece179 (n : ℕ) (ha : 80487≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤86328
  · exact from_row newv5673aea5bb (by decide : (21607870+1)^400≤80487^599) ha h
  · exact piece178 n (by unfold Good at hg; omega) hb hg

private theorem piece180 (n : ℕ) (ha : 77513≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤80486
  · exact from_row newv4d4c80c879 (by decide : (19826687+1)^400≤77513^599) ha h
  · exact piece179 n (by unfold Good at hg; omega) hb hg

private theorem piece181 (n : ℕ) (ha : 72942≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤77512
  · exact from_row Erdos142Nroot.rowv8075caf8ce (by decide : (19155822+1)^400≤72942^599) ha h
  · exact piece180 n (by unfold Good at hg; omega) hb hg

private theorem piece182 (n : ℕ) (ha : 68961≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤72941
  · exact from_row newv8cb2251ddc (by decide : (17574522+1)^400≤68961^599) ha h
  · exact piece181 n (by unfold Good at hg; omega) hb hg

private theorem piece183 (n : ℕ) (ha : 61436≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤68960
  · exact from_row newv303d082c0a (by decide : (14697096+1)^400≤61436^599) ha h
  · exact piece182 n (by unfold Good at hg; omega) hb hg

private theorem piece184 (n : ℕ) (ha : 55568≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤61435
  · exact from_row newv2d90c9251a (by decide : (12721678+1)^400≤55568^599) ha h
  · exact piece183 n (by unfold Good at hg; omega) hb hg

private theorem piece185 (n : ℕ) (ha : 54366≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤55567
  · exact from_row newv74b90c7202 (by decide : (11304718+1)^400≤54366^599) ha h
  · exact piece184 n (by unfold Good at hg; omega) hb hg

private theorem piece186 (n : ℕ) (ha : 50497≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤54365
  · exact from_row newv0202ce09c9 (by decide : (10946111+1)^400≤50497^599) ha h
  · exact piece185 n (by unfold Good at hg; omega) hb hg

private theorem piece187 (n : ℕ) (ha : 48707≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤50496
  · exact from_row newvbfd6a8516e (by decide : (9178185+1)^400≤48707^599) ha h
  · exact piece186 n (by unfold Good at hg; omega) hb hg

private theorem piece188 (n : ℕ) (ha : 44365≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤48706
  · exact from_row Erdos142Nroot.rowvc0a15e0a60 (by decide : (9097668+1)^400≤44365^599) ha h
  · exact piece187 n (by unfold Good at hg; omega) hb hg

private theorem piece189 (n : ℕ) (ha : 40745≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤44364
  · exact from_row newvfcc55327c2 (by decide : (7825955+1)^400≤40745^599) ha h
  · exact piece188 n (by unfold Good at hg; omega) hb hg

private theorem piece190 (n : ℕ) (ha : 39888≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤40744
  · exact from_row newv540712b2a3 (by decide : (7132232+1)^400≤39888^599) ha h
  · exact piece189 n (by unfold Good at hg; omega) hb hg

private theorem piece191 (n : ℕ) (ha : 36947≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤39887
  · exact from_row newv4214699bca (by decide : (6757043+1)^400≤36947^599) ha h
  · exact piece190 n (by unfold Good at hg; omega) hb hg

private theorem piece192 (n : ℕ) (ha : 35674≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤36946
  · exact from_row newvf795f8f927 (by decide : (6278368+1)^400≤35674^599) ha h
  · exact piece191 n (by unfold Good at hg; omega) hb hg

private theorem piece193 (n : ℕ) (ha : 33831≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤35673
  · exact from_row Erdos142Nroot.rowv9f84145928 (by decide : (6062264+1)^400≤33831^599) ha h
  · exact piece192 n (by unfold Good at hg; omega) hb hg

private theorem piece194 (n : ℕ) (ha : 29998≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤33830
  · exact from_row newvb139518b41 (by decide : (5003130+1)^400≤29998^599) ha h
  · exact piece193 n (by unfold Good at hg; omega) hb hg

private theorem piece195 (n : ℕ) (ha : 28985≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤29997
  · exact from_row newve32db2e4e3 (by decide : (4347386+1)^400≤28985^599) ha h
  · exact piece194 n (by unfold Good at hg; omega) hb hg

private theorem piece196 (n : ℕ) (ha : 26954≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤28984
  · exact from_row Erdos142Nroot.rowv579a276fc4 (by decide : (4313757+1)^400≤26954^599) ha h
  · exact piece195 n (by unfold Good at hg; omega) hb hg

private theorem piece197 (n : ℕ) (ha : 24501≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤26953
  · exact from_row newvd03f6e1417 (by decide : (3716433+1)^400≤24501^599) ha h
  · exact piece196 n (by unfold Good at hg; omega) hb hg

private theorem piece198 (n : ℕ) (ha : 21478≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤24500
  · exact from_row newv161533f6f7 (by decide : (3038015+1)^400≤21478^599) ha h
  · exact piece197 n (by unfold Good at hg; omega) hb hg

private theorem piece199 (n : ℕ) (ha : 20776≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤21477
  · exact from_row newv7a3da74b04 (by decide : (2668236+1)^400≤20776^599) ha h
  · exact piece198 n (by unfold Good at hg; omega) hb hg

private theorem piece200 (n : ℕ) (ha : 18224≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤20775
  · exact from_row Erdos142Nroot.rowv6baa8c8571 (by decide : (2400528+1)^400≤18224^599) ha h
  · exact piece199 n (by unfold Good at hg; omega) hb hg

private theorem piece201 (n : ℕ) (ha : 16556≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤18223
  · exact from_row newv3e41b773bd (by decide : (2050775+1)^400≤16556^599) ha h
  · exact piece200 n (by unfold Good at hg; omega) hb hg

private theorem piece202 (n : ℕ) (ha : 15039≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤16555
  · exact from_row newvcdcc4249d0 (by decide : (1794786+1)^400≤15039^599) ha h
  · exact piece201 n (by unfold Good at hg; omega) hb hg

private theorem piece203 (n : ℕ) (ha : 14565≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤15038
  · exact from_row newvc9bbacff03 (by decide : (1588588+1)^400≤14565^599) ha h
  · exact piece202 n (by unfold Good at hg; omega) hb hg

private theorem piece204 (n : ℕ) (ha : 13273≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤14564
  · exact from_row Erdos142Nroot.rowva49eaf90c9 (by decide : (1493280+1)^400≤13273^599) ha h
  · exact piece203 n (by unfold Good at hg; omega) hb hg

private theorem piece205 (n : ℕ) (ha : 12220≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤13272
  · exact from_row newv8c59ce7cdb (by decide : (1306541+1)^400≤12220^599) ha h
  · exact piece204 n (by unfold Good at hg; omega) hb hg

private theorem piece206 (n : ℕ) (ha : 10343≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤12219
  · exact from_row newvd480b51b51 (by decide : (1015660+1)^400≤10343^599) ha h
  · exact piece205 n (by unfold Good at hg; omega) hb hg

private theorem piece207 (n : ℕ) (ha : 10029≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤10342
  · exact from_row newvb6e11d103b (by decide : (925748+1)^400≤10029^599) ha h
  · exact piece206 n (by unfold Good at hg; omega) hb hg

private theorem piece208 (n : ℕ) (ha : 8923≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤10028
  · exact from_row Erdos142Nroot.rowvd8f4843473 (by decide : (805330+1)^400≤8923^599) ha h
  · exact piece207 n (by unfold Good at hg; omega) hb hg

private theorem piece209 (n : ℕ) (ha : 7900≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤8922
  · exact from_row newv0e9d518f7d (by decide : (681451+1)^400≤7900^599) ha h
  · exact piece208 n (by unfold Good at hg; omega) hb hg

private theorem piece210 (n : ℕ) (ha : 7713≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤7899
  · exact from_row newv1b12b3c741 (by decide : (618560+1)^400≤7713^599) ha h
  · exact piece209 n (by unfold Good at hg; omega) hb hg

private theorem piece211 (n : ℕ) (ha : 6969≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤7712
  · exact from_row newv1c7562d7ef (by decide : (558426+1)^400≤6969^599) ha h
  · exact piece210 n (by unfold Good at hg; omega) hb hg

private theorem piece212 (n : ℕ) (ha : 6766≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤6968
  · exact from_row newv02178ccb5d (by decide : (495180+1)^400≤6766^599) ha h
  · exact piece211 n (by unfold Good at hg; omega) hb hg

private theorem piece213 (n : ℕ) (ha : 6146≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤6765
  · exact from_row Erdos142Nroot.rowv1f79f191cd (by decide : (471392+1)^400≤6146^599) ha h
  · exact piece212 n (by unfold Good at hg; omega) hb hg

private theorem piece214 (n : ℕ) (ha : 5058≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤6145
  · exact from_row newvf00e4cee75 (by decide : (348817+1)^400≤5058^599) ha h
  · exact piece213 n (by unfold Good at hg; omega) hb hg

private theorem piece215 (n : ℕ) (ha : 4900≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤5057
  · exact from_row seedfringe2ae0f87e (by decide : (281977+1)^400≤4900^599) ha h
  · exact piece214 n (by unfold Good at hg; omega) hb hg

private theorem piece216 (n : ℕ) (ha : 4107≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤4899
  · exact from_row Erdos142Nroot.rowv81cef8ee90 (by decide : (257760+1)^400≤4107^599) ha h
  · exact piece215 n (by unfold Good at hg; omega) hb hg

private theorem piece217 (n : ℕ) (ha : 3643≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤4106
  · exact from_row newve9db3c8747 (by decide : (215168+1)^400≤3643^599) ha h
  · exact piece216 n (by unfold Good at hg; omega) hb hg

private theorem piece218 (n : ℕ) (ha : 3288≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3642
  · exact from_row newv2ba6227411 (by decide : (183065+1)^400≤3288^599) ha h
  · exact piece217 n (by unfold Good at hg; omega) hb hg

private theorem piece219 (n : ℕ) (ha : 3201≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3287
  · exact from_row newvf2dc87faaa (by decide : (156014+1)^400≤3201^599) ha h
  · exact piece218 n (by unfold Good at hg; omega) hb hg

private theorem piece220 (n : ℕ) (ha : 2661≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤3200
  · exact from_row Erdos142Nroot.rowve40fbf654c (by decide : (131929+1)^400≤2661^599) ha h
  · exact piece219 n (by unfold Good at hg; omega) hb hg

private theorem piece221 (n : ℕ) (ha : 2572≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2660
  · exact from_row newva0a9ff9138 (by decide : (109331+1)^400≤2572^599) ha h
  · exact piece220 n (by unfold Good at hg; omega) hb hg

private theorem piece222 (n : ℕ) (ha : 2229≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2571
  · exact from_row seedfringe06f82042 (by decide : (102850+1)^400≤2229^599) ha h
  · exact piece221 n (by unfold Good at hg; omega) hb hg

private theorem piece223 (n : ℕ) (ha : 1913≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2228
  · exact from_row Erdos142Nroot.rowvd2145784b4 (by decide : (82080+1)^400≤1913^599) ha h
  · exact piece222 n (by unfold Good at hg; omega) hb hg

private theorem piece224 (n : ℕ) (ha : 1691≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1912
  · exact from_row newv847bb13064 (by decide : (67247+1)^400≤1691^599) ha h
  · exact piece223 n (by unfold Good at hg; omega) hb hg

private theorem piece225 (n : ℕ) (ha : 1437≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1690
  · exact from_row newvb4860d7425 (by decide : (53219+1)^400≤1437^599) ha h
  · exact piece224 n (by unfold Good at hg; omega) hb hg

private theorem piece226 (n : ℕ) (ha : 1255≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1436
  · exact from_row newv333e68bbe2 (by decide : (43081+1)^400≤1255^599) ha h
  · exact piece225 n (by unfold Good at hg; omega) hb hg

private theorem piece227 (n : ℕ) (ha : 1056≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1254
  · exact from_row newv444034d794 (by decide : (33327+1)^400≤1056^599) ha h
  · exact piece226 n (by unfold Good at hg; omega) hb hg

private theorem piece228 (n : ℕ) (ha : 1041≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1055
  · exact from_row newvd7e0534521 (by decide : (27278+1)^400≤1041^599) ha h
  · exact piece227 n (by unfold Good at hg; omega) hb hg

private theorem piece229 (n : ℕ) (ha : 898≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1040
  · exact from_row Erdos142Nroot.rowv0e23b0232b (by decide : (26054+1)^400≤898^599) ha h
  · exact piece228 n (by unfold Good at hg; omega) hb hg

private theorem piece230 (n : ℕ) (ha : 878≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤897
  · exact from_row newvc767adefb7 (by decide : (22077+1)^400≤878^599) ha h
  · exact piece229 n (by unfold Good at hg; omega) hb hg

private theorem piece231 (n : ℕ) (ha : 760≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤877
  · exact from_row Erdos142Nroot.rowv0bf040b83e (by decide : (20261+1)^400≤760^599) ha h
  · exact piece230 n (by unfold Good at hg; omega) hb hg

private theorem piece232 (n : ℕ) (ha : 744≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤759
  · exact from_row newv3409123f52 (by decide : (15874+1)^400≤744^599) ha h
  · exact piece231 n (by unfold Good at hg; omega) hb hg

private theorem piece233 (n : ℕ) (ha : 636≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤743
  · exact from_row Erdos142Nroot.rowv34e5366707 (by decide : (15775+1)^400≤636^599) ha h
  · exact piece232 n (by unfold Good at hg; omega) hb hg

private theorem piece234 (n : ℕ) (ha : 510≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤635
  · exact from_row newv7b6584791a (by decide : (11178+1)^400≤510^599) ha h
  · exact piece233 n (by unfold Good at hg; omega) hb hg

private theorem piece235 (n : ℕ) (ha : 501≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤509
  · exact from_row newv8fc8c11f1f (by decide : (8657+1)^400≤501^599) ha h
  · exact piece234 n (by unfold Good at hg; omega) hb hg

private theorem piece236 (n : ℕ) (ha : 416≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤500
  · exact from_row newvbc4a068085 (by decide : (8227+1)^400≤416^599) ha h
  · exact piece235 n (by unfold Good at hg; omega) hb hg

private theorem piece237 (n : ℕ) (ha : 409≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤415
  · exact from_row newvf3659d0983 (by decide : (6928+1)^400≤409^599) ha h
  · exact piece236 n (by unfold Good at hg; omega) hb hg

private theorem piece238 (n : ℕ) (ha : 366≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤408
  · exact from_row newv29fd3b847c (by decide : (6895+1)^400≤366^599) ha h
  · exact piece237 n (by unfold Good at hg; omega) hb hg

private theorem piece239 (n : ℕ) (ha : 315≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤365
  · exact from_row newvd6b2f3bc7d (by decide : (5436+1)^400≤315^599) ha h
  · exact piece238 n (by unfold Good at hg; omega) hb hg

private theorem piece240 (n : ℕ) (ha : 244≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤314
  · exact from_row newv00b85233f1 (by decide : (3743+1)^400≤244^599) ha h
  · exact piece239 n (by unfold Good at hg; omega) hb hg

private theorem piece241 (n : ℕ) (ha : 198≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤243
  · exact from_row newv1e4f582a2a (by decide : (2724+1)^400≤198^599) ha h
  · exact piece240 n (by unfold Good at hg; omega) hb hg

private theorem piece242 (n : ℕ) (ha : 173≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤197
  · exact from_row newv4863152b15 (by decide : (2239+1)^400≤173^599) ha h
  · exact piece241 n (by unfold Good at hg; omega) hb hg

private theorem piece243 (n : ℕ) (ha : 150≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤172
  · exact from_row newvcc3fcc7f11 (by decide : (1798+1)^400≤150^599) ha h
  · exact piece242 n (by unfold Good at hg; omega) hb hg

private theorem piece244 (n : ℕ) (ha : 116≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤149
  · exact from_row seed149 (by decide : (1232+1)^400≤116^599) ha h
  · exact piece243 n (by unfold Good at hg; omega) hb hg

private theorem piece245 (n : ℕ) (ha : 115≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤115
  · exact from_row seed115 (by decide : (896+1)^400≤115^599) ha h
  · exact piece244 n (by unfold Good at hg; omega) hb hg

private theorem piece246 (n : ℕ) (ha : 93≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤114
  · exact from_row seed114 (by decide : (863+1)^400≤93^599) ha h
  · exact piece245 n (by unfold Good at hg; omega) hb hg

private theorem piece247 (n : ℕ) (ha : 91≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤92
  · exact from_row seed92 (by decide : (669+1)^400≤91^599) ha h
  · exact piece246 n (by unfold Good at hg; omega) hb hg

private theorem piece248 (n : ℕ) (ha : 77≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤90
  · exact from_row seed90 (by decide : (662+1)^400≤77^599) ha h
  · exact piece247 n (by unfold Good at hg; omega) hb hg

private theorem piece249 (n : ℕ) (ha : 60≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤76
  · exact from_row seed76 (by decide : (456+1)^400≤60^599) ha h
  · exact piece248 n (by unfold Good at hg; omega) hb hg

private theorem piece250 (n : ℕ) (ha : 48≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤59
  · exact from_row seed59 (by decide : (323+1)^400≤48^599) ha h
  · exact piece249 n (by unfold Good at hg; omega) hb hg

private theorem piece251 (n : ℕ) (ha : 39≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤47
  · exact from_row seed47 (by decide : (238+1)^400≤39^599) ha h
  · exact piece250 n (by unfold Good at hg; omega) hb hg

private theorem piece252 (n : ℕ) (ha : 31≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤38
  · exact from_row seed38 (by decide : (164+1)^400≤31^599) ha h
  · exact piece251 n (by unfold Good at hg; omega) hb hg

private theorem piece253 (n : ℕ) (ha : 24≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤30
  · exact from_row seed30 (by decide : (113+1)^400≤24^599) ha h
  · exact piece252 n (by unfold Good at hg; omega) hb hg

private theorem piece254 (n : ℕ) (ha : 19≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤23
  · exact from_row seed23 (by decide : (81+1)^400≤19^599) ha h
  · exact piece253 n (by unfold Good at hg; omega) hb hg

private theorem piece255 (n : ℕ) (ha : 15≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤18
  · exact from_row seed18 (by decide : (53+1)^400≤15^599) ha h
  · exact piece254 n (by unfold Good at hg; omega) hb hg

private theorem piece256 (n : ℕ) (ha : 11≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤14
  · exact from_row seed14 (by decide : (35+1)^400≤11^599) ha h
  · exact piece255 n (by unfold Good at hg; omega) hb hg

private theorem piece257 (n : ℕ) (ha : 9≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤10
  · exact from_row seed10 (by decide : (23+1)^400≤9^599) ha h
  · exact piece256 n (by unfold Good at hg; omega) hb hg

private theorem piece258 (n : ℕ) (ha : 6≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤8
  · exact from_row seed8 (by decide : (13+1)^400≤6^599) ha h
  · exact piece257 n (by unfold Good at hg; omega) hb hg

private theorem piece259 (n : ℕ) (ha : 5≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤5
  · exact from_row seed5 (by decide : (8+1)^400≤5^599) ha h
  · exact piece258 n (by unfold Good at hg; omega) hb hg

private theorem piece260 (n : ℕ) (ha : 3≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤4
  · exact from_row seed4 (by decide : (4+1)^400≤3^599) ha h
  · exact piece259 n (by unfold Good at hg; omega) hb hg

private theorem piece261 (n : ℕ) (ha : 2≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤2
  · exact from_row seed2 (by decide : (1+1)^400≤2^599) ha h
  · exact piece260 n (by unfold Good at hg; omega) hb hg

private theorem piece262 (n : ℕ) (ha : 1≤n) (hb : n≤3129004479000576) (hg : Good n) : Bound n := by
  by_cases h : n≤1
  · exact from_row seed1 (by decide : (0+1)^400≤1^599) ha h
  · exact piece261 n (by unfold Good at hg; omega) hb hg

theorem finite_bound (n : ℕ) (hn : 1≤n) (hi : n≤3129004479000576) (hg : Good n) : Bound n := piece262 n hn hi hg
end Erdos142Graded
