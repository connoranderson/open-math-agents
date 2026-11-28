import PowerProducts
import TailRows
import PowerSphere0
import PowerSphere1
import PowerSphere2

set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000
namespace Erdos142Power
open Erdos142Nroot
def Bound (n : ℕ) : Prop := ∃ w, Pack n w ∧ (w+1)^5000≤n^7499

private theorem from_row {n k w a : ℕ} (row : Pack k w) (h : (w+1)^5000≤a^7499) (lo : a≤n) (hi : n≤k) : Bound n :=
  ⟨w,pack_shrink row hi,h.trans (Nat.pow_le_pow_left lo 7499)⟩

private theorem piece1 (n : ℕ) (ha : 1461917158776833≤n) (hb : n≤2409308504186880) : Bound n := by
  exact from_row Erdos142Nroot.seedRow55 (by decide : (50335179077757690429687+1)^5000≤1461917158776833^7499) ha (by omega)

private theorem piece2 (n : ℕ) (ha : 84573007167489≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1461917158776832
  · exact from_row Erdos142Nroot.seedRow54 (by decide : (706727888867864868673+1)^5000≤84573007167489^7499) ha h
  · exact piece1 n (by omega) hb

private theorem piece3 (n : ℕ) (ha : 8118727458817≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤84573007167488
  · exact from_row Erdos142Nroot.seedRow53 (by decide : (22397718228548260937+1)^5000≤8118727458817^7499) ha h
  · exact piece2 n (by omega) hb

private theorem piece4 (n : ℕ) (ha : 1154548916225≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8118727458816
  · exact from_row Erdos142Nroot.seedRow52 (by decide : (1173998345836914062+1)^5000≤1154548916225^7499) ha h
  · exact piece3 n (by omega) hb

private theorem piece5 (n : ℕ) (ha : 221387792385≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1154548916224
  · exact from_row Erdos142Nroot.seedRow51 (by decide : (102966139698837187+1)^5000≤221387792385^7499) ha h
  · exact piece4 n (by omega) hb

private theorem piece6 (n : ℕ) (ha : 58587359233≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤221387792384
  · exact from_row Erdos142Nroot.seedRow50 (by decide : (12704238448202415+1)^5000≤58587359233^7499) ha h
  · exact piece5 n (by omega) hb

private theorem piece7 (n : ℕ) (ha : 18778697729≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤58587359232
  · exact from_row Erdos142Nroot.seedRow49 (by decide : (2367748019088463+1)^5000≤18778697729^7499) ha h
  · exact piece6 n (by omega) hb

private theorem piece8 (n : ℕ) (ha : 6903382017≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18778697728
  · exact from_row Erdos142Nroot.seedRow48 (by decide : (559257901384261+1)^5000≤6903382017^7499) ha h
  · exact piece7 n (by omega) hb

private theorem piece9 (n : ℕ) (ha : 3059261441≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6903382016
  · exact from_row Erdos142Nroot.seedRow47 (by decide : (167389731038137+1)^5000≤3059261441^7499) ha h
  · exact piece8 n (by omega) hb

private theorem piece10 (n : ℕ) (ha : 1465600001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3059261440
  · exact from_row Erdos142Nroot.seedRow46 (by decide : (55663627866877+1)^5000≤1465600001^7499) ha h
  · exact piece9 n (by omega) hb

private theorem piece11 (n : ℕ) (ha : 796841985≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1465600000
  · exact from_row Erdos142Nroot.seedRow45 (by decide : (20713255606824+1)^5000≤796841985^7499) ha h
  · exact piece10 n (by omega) hb

private theorem piece12 (n : ℕ) (ha : 489842689≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤796841984
  · exact from_row Erdos142Nroot.seedRow44 (by decide : (10341582229687+1)^5000≤489842689^7499) ha h
  · exact piece11 n (by omega) hb

private theorem piece13 (n : ℕ) (ha : 475443201≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤489842688
  · exact from_row capvb1fb420d76 (by decide : (9646092545184+1)^5000≤475443201^7499) ha h
  · exact piece12 n (by omega) hb

private theorem piece14 (n : ℕ) (ha : 297328641≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤475443200
  · exact from_row Erdos142Nroot.seedRow43 (by decide : (5088619335937+1)^5000≤297328641^7499) ha h
  · exact piece13 n (by omega) hb

private theorem piece15 (n : ℕ) (ha : 197585067≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤297328640
  · exact from_row Erdos142Nroot.seedRow42 (by decide : (2766763422193+1)^5000≤197585067^7499) ha h
  · exact piece14 n (by omega) hb

private theorem piece16 (n : ℕ) (ha : 197345281≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤197585066
  · exact from_row newv5d855e2c9c (by decide : (2682695798318+1)^5000≤197345281^7499) ha h
  · exact piece15 n (by omega) hb

private theorem piece17 (n : ℕ) (ha : 137035265≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤197345280
  · exact from_row Erdos142Nroot.seedRow41 (by decide : (1569214188360+1)^5000≤137035265^7499) ha h
  · exact piece16 n (by omega) hb

private theorem piece18 (n : ℕ) (ha : 103578625≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤137035264
  · exact from_row Erdos142Nroot.seedRow40 (by decide : (1025222549269+1)^5000≤103578625^7499) ha h
  · exact piece17 n (by omega) hb

private theorem piece19 (n : ℕ) (ha : 80153601≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤103578624
  · exact from_row Erdos142Nroot.seedRow39 (by decide : (709322695312+1)^5000≤80153601^7499) ha h
  · exact piece18 n (by omega) hb

private theorem piece20 (n : ℕ) (ha : 62216193≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤80153600
  · exact from_row Erdos142Nroot.seedRow38 (by decide : (462601757812+1)^5000≤62216193^7499) ha h
  · exact piece19 n (by omega) hb

private theorem piece21 (n : ℕ) (ha : 50509825≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤62216192
  · exact from_row Erdos142Nroot.seedRow37 (by decide : (339241289062+1)^5000≤50509825^7499) ha h
  · exact piece20 n (by omega) hb

private theorem piece22 (n : ℕ) (ha : 42915841≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤50509824
  · exact from_row Erdos142Nroot.seedRow36 (by decide : (265269115237+1)^5000≤42915841^7499) ha h
  · exact piece21 n (by omega) hb

private theorem piece23 (n : ℕ) (ha : 41322497≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤42915840
  · exact from_row capv1726595c7a (by decide : (211438476562+1)^5000≤41322497^7499) ha h
  · exact piece22 n (by omega) hb

private theorem piece24 (n : ℕ) (ha : 34174977≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤41322496
  · exact from_row Erdos142Nroot.seedRow35 (by decide : (194530684507+1)^5000≤34174977^7499) ha h
  · exact piece23 n (by omega) hb

private theorem piece25 (n : ℕ) (ha : 27611137≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤34174976
  · exact from_row Erdos142Nroot.seedRow34 (by decide : (142655835305+1)^5000≤27611137^7499) ha h
  · exact piece24 n (by omega) hb

private theorem piece26 (n : ℕ) (ha : 23623681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤27611136
  · exact from_row Erdos142Nroot.seedRow33 (by decide : (113706914062+1)^5000≤23623681^7499) ha h
  · exact piece25 n (by omega) hb

private theorem piece27 (n : ℕ) (ha : 20594177≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23623680
  · exact from_row Erdos142Nroot.seedRow32 (by decide : (90780986103+1)^5000≤20594177^7499) ha h
  · exact piece26 n (by omega) hb

private theorem piece28 (n : ℕ) (ha : 18780161≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20594176
  · exact from_row Erdos142Nroot.seedRow31 (by decide : (79389924187+1)^5000≤18780161^7499) ha h
  · exact piece27 n (by omega) hb

private theorem piece29 (n : ℕ) (ha : 17927169≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18780160
  · exact from_row Erdos142Nroot.seedRow30 (by decide : (72358945312+1)^5000≤17927169^7499) ha h
  · exact piece28 n (by omega) hb

private theorem piece30 (n : ℕ) (ha : 17368065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17927168
  · exact from_row capv1705e98e58 (by decide : (70479492187+1)^5000≤17368065^7499) ha h
  · exact piece29 n (by omega) hb

private theorem piece31 (n : ℕ) (ha : 16998401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17368064
  · exact from_row Erdos142Nroot.seedRow29 (by decide : (62676255937+1)^5000≤16998401^7499) ha h
  · exact piece30 n (by omega) hb

private theorem piece32 (n : ℕ) (ha : 15777793≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16998400
  · exact from_row Erdos142Nroot.seedRow28 (by decide : (61149051562+1)^5000≤15777793^7499) ha h
  · exact piece31 n (by omega) hb

private theorem piece33 (n : ℕ) (ha : 15037953≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤15777792
  · exact from_row Erdos142Nroot.seedRow27 (by decide : (57665039062+1)^5000≤15037953^7499) ha h
  · exact piece32 n (by omega) hb

private theorem piece34 (n : ℕ) (ha : 14813697≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤15037952
  · exact from_row Erdos142Nroot.seedRow26 (by decide : (55411770738+1)^5000≤14813697^7499) ha h
  · exact piece33 n (by omega) hb

private theorem piece35 (n : ℕ) (ha : 14457857≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14813696
  · exact from_row capv122b8ba25a (by decide : (54319421812+1)^5000≤14457857^7499) ha h
  · exact piece34 n (by omega) hb

private theorem piece36 (n : ℕ) (ha : 13541377≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14457856
  · exact from_row Erdos142Nroot.seedRow20 (by decide : (49481254687+1)^5000≤13541377^7499) ha h
  · exact piece35 n (by omega) hb

private theorem piece37 (n : ℕ) (ha : 12829185≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13541376
  · exact from_row Erdos142Nroot.seedRow19 (by decide : (44842637812+1)^5000≤12829185^7499) ha h
  · exact piece36 n (by omega) hb

private theorem piece38 (n : ℕ) (ha : 12418561≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12829184
  · exact from_row capv762121a141 (by decide : (42883754062+1)^5000≤12418561^7499) ha h
  · exact piece37 n (by omega) hb

private theorem piece39 (n : ℕ) (ha : 11546625≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤12418560
  · exact from_row Erdos142Nroot.seedRow17 (by decide : (39064148437+1)^5000≤11546625^7499) ha h
  · exact piece38 n (by omega) hb

private theorem piece40 (n : ℕ) (ha : 11135361≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11546624
  · exact from_row Erdos142Nroot.seedRow16 (by decide : (36762548091+1)^5000≤11135361^7499) ha h
  · exact piece39 n (by omega) hb

private theorem piece41 (n : ℕ) (ha : 10779649≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11135360
  · exact from_row Erdos142Nroot.seedRow14 (by decide : (34403864062+1)^5000≤10779649^7499) ha h
  · exact piece40 n (by omega) hb

private theorem piece42 (n : ℕ) (ha : 10468865≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10779648
  · exact from_row Erdos142Nroot.seedRow13 (by decide : (32884601062+1)^5000≤10468865^7499) ha h
  · exact piece41 n (by omega) hb

private theorem piece43 (n : ℕ) (ha : 9860609≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10468864
  · exact from_row Erdos142Nroot.seedRow12 (by decide : (30840117187+1)^5000≤9860609^7499) ha h
  · exact piece42 n (by omega) hb

private theorem piece44 (n : ℕ) (ha : 9834313≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤9860608
  · exact from_row Erdos142Nroot.seedRow11 (by decide : (30291848437+1)^5000≤9834313^7499) ha h
  · exact piece43 n (by omega) hb

private theorem piece45 (n : ℕ) (ha : 9125889≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤9834312
  · exact from_row Erdos142Nroot.rowvadde532217 (by decide : (26379762072+1)^5000≤9125889^7499) ha h
  · exact piece44 n (by omega) hb

private theorem piece46 (n : ℕ) (ha : 8640001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤9125888
  · exact from_row Erdos142Nroot.seedRow07 (by decide : (24347460937+1)^5000≤8640001^7499) ha h
  · exact piece45 n (by omega) hb

private theorem piece47 (n : ℕ) (ha : 8354305≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8640000
  · exact from_row newva2130541c0 (by decide : (23994280679+1)^5000≤8354305^7499) ha h
  · exact piece46 n (by omega) hb

private theorem piece48 (n : ℕ) (ha : 8192001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8354304
  · exact from_row Erdos142Nroot.seedRow05 (by decide : (23048929687+1)^5000≤8192001^7499) ha h
  · exact piece47 n (by omega) hb

private theorem piece49 (n : ℕ) (ha : 8071937≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8192000
  · exact from_row newva48fdf5b38 (by decide : (22704874429+1)^5000≤8071937^7499) ha h
  · exact piece48 n (by omega) hb

private theorem piece50 (n : ℕ) (ha : 7888897≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8071936
  · exact from_row Erdos142Nroot.seedRow03 (by decide : (21101132812+1)^5000≤7888897^7499) ha h
  · exact piece49 n (by omega) hb

private theorem piece51 (n : ℕ) (ha : 7296001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7888896
  · exact from_row Erdos142Nroot.seedRow02 (by decide : (19221679687+1)^5000≤7296001^7499) ha h
  · exact piece50 n (by omega) hb

private theorem piece52 (n : ℕ) (ha : 7040001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7296000
  · exact from_row Erdos142Nroot.rowv53222e6dd5 (by decide : (17963186929+1)^5000≤7040001^7499) ha h
  · exact piece51 n (by omega) hb

private theorem piece53 (n : ℕ) (ha : 6784001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7040000
  · exact from_row newv5042793fa7 (by decide : (17484858804+1)^5000≤6784001^7499) ha h
  · exact piece52 n (by omega) hb

private theorem piece54 (n : ℕ) (ha : 6528001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6784000
  · exact from_row newv04137d8055 (by decide : (16528202554+1)^5000≤6528001^7499) ha h
  · exact piece53 n (by omega) hb

private theorem piece55 (n : ℕ) (ha : 6429697≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6528000
  · exact from_row newv945bb40708 (by decide : (15966686929+1)^5000≤6429697^7499) ha h
  · exact piece54 n (by omega) hb

private theorem piece56 (n : ℕ) (ha : 6324097≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6429696
  · exact from_row capv75b85739ba (by decide : (15326659991+1)^5000≤6324097^7499) ha h
  · exact piece55 n (by omega) hb

private theorem piece57 (n : ℕ) (ha : 6150401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6324096
  · exact from_row capvf590112aec (by decide : (15092813939+1)^5000≤6150401^7499) ha h
  · exact piece56 n (by omega) hb

private theorem piece58 (n : ℕ) (ha : 5959681≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6150400
  · exact from_row Erdos142Nroot.rowva4bc13948f (by decide : (14462505679+1)^5000≤5959681^7499) ha h
  · exact piece57 n (by omega) hb

private theorem piece59 (n : ℕ) (ha : 5579521≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5959680
  · exact from_row capvfba08a9d75 (by decide : (12968712300+1)^5000≤5579521^7499) ha h
  · exact piece58 n (by omega) hb

private theorem piece60 (n : ℕ) (ha : 5529601≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5579520
  · exact from_row capv1fb4d20639 (by decide : (12539994538+1)^5000≤5529601^7499) ha h
  · exact piece59 n (by omega) hb

private theorem piece61 (n : ℕ) (ha : 5248001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5529600
  · exact from_row Erdos142Nroot.rowv38b3fe95f5 (by decide : (11983195145+1)^5000≤5248001^7499) ha h
  · exact piece60 n (by omega) hb

private theorem piece62 (n : ℕ) (ha : 5189821≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5248000
  · exact from_row Erdos142Nroot.rowv5c109c4eb5 (by decide : (11786515054+1)^5000≤5189821^7499) ha h
  · exact piece61 n (by omega) hb

private theorem piece63 (n : ℕ) (ha : 5184001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5189820
  · exact from_row newvd9e80078fe (by decide : (11764560040+1)^5000≤5184001^7499) ha h
  · exact piece62 n (by omega) hb

private theorem piece64 (n : ℕ) (ha : 5120001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5184000
  · exact from_row Erdos142Nroot.rowv739904faab (by decide : (11412171304+1)^5000≤5120001^7499) ha h
  · exact piece63 n (by omega) hb

private theorem piece65 (n : ℕ) (ha : 4992001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5120000
  · exact from_row Erdos142Nroot.rowv9592499ac8 (by decide : (9977186929+1)^5000≤4992001^7499) ha h
  · exact piece64 n (by omega) hb

private theorem piece66 (n : ℕ) (ha : 4608001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4992000
  · exact from_row newv06d62a8d9b (by decide : (9769218179+1)^5000≤4608001^7499) ha h
  · exact piece65 n (by omega) hb

private theorem piece67 (n : ℕ) (ha : 4352001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4608000
  · exact from_row newvd42a3613e5 (by decide : (8791765054+1)^5000≤4352001^7499) ha h
  · exact piece66 n (by omega) hb

private theorem piece68 (n : ℕ) (ha : 4160001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4352000
  · exact from_row newv2fc145b9fb (by decide : (8417421304+1)^5000≤4160001^7499) ha h
  · exact piece67 n (by omega) hb

private theorem piece69 (n : ℕ) (ha : 4032001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4160000
  · exact from_row Erdos142Nroot.rowvfdef1af029 (by decide : (7959890054+1)^5000≤4032001^7499) ha h
  · exact piece68 n (by omega) hb

private theorem piece70 (n : ℕ) (ha : 3776001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4032000
  · exact from_row Erdos142Nroot.rowve2f1615522 (by decide : (7273593179+1)^5000≤3776001^7499) ha h
  · exact piece69 n (by omega) hb

private theorem piece71 (n : ℕ) (ha : 3584001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3776000
  · exact from_row Erdos142Nroot.rowv2c50c8bc5b (by decide : (6732874429+1)^5000≤3584001^7499) ha h
  · exact piece70 n (by omega) hb

private theorem piece72 (n : ℕ) (ha : 3392001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3584000
  · exact from_row Erdos142Nroot.rowvbbec8a0df1 (by decide : (6212952554+1)^5000≤3392001^7499) ha h
  · exact piece71 n (by omega) hb

private theorem piece73 (n : ℕ) (ha : 3264001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3392000
  · exact from_row Erdos142Nroot.rowv961b580da2 (by decide : (5651436929+1)^5000≤3264001^7499) ha h
  · exact piece72 n (by omega) hb

private theorem piece74 (n : ℕ) (ha : 3136001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3264000
  · exact from_row Erdos142Nroot.rowv5239b45faa (by decide : (5464265054+1)^5000≤3136001^7499) ha h
  · exact piece73 n (by omega) hb

private theorem piece75 (n : ℕ) (ha : 3072001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3136000
  · exact from_row Erdos142Nroot.rowv12bd6ad49b (by decide : (5277093179+1)^5000≤3072001^7499) ha h
  · exact piece74 n (by omega) hb

private theorem piece76 (n : ℕ) (ha : 3008001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3072000
  · exact from_row newvddc5bd0511 (by decide : (5089921304+1)^5000≤3008001^7499) ha h
  · exact piece75 n (by omega) hb

private theorem piece77 (n : ℕ) (ha : 2944001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3008000
  · exact from_row Erdos142Nroot.rowv6df0cad2ba (by decide : (4965140054+1)^5000≤2944001^7499) ha h
  · exact piece76 n (by omega) hb

private theorem piece78 (n : ℕ) (ha : 2880001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2944000
  · exact from_row Erdos142Nroot.rowvcab5efbc89 (by decide : (4840358804+1)^5000≤2880001^7499) ha h
  · exact piece77 n (by omega) hb

private theorem piece79 (n : ℕ) (ha : 2817626≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2880000
  · exact from_row Erdos142Nroot.rowvfe43fd3adc (by decide : (4715577554+1)^5000≤2817626^7499) ha h
  · exact piece78 n (by omega) hb

private theorem piece80 (n : ℕ) (ha : 2816001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2817625
  · exact from_row newvae371e6b2d (by decide : (4700169492+1)^5000≤2816001^7499) ha h
  · exact piece79 n (by omega) hb

private theorem piece81 (n : ℕ) (ha : 2764801≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2816000
  · exact from_row Erdos142Nroot.rowv6c75a9dfcb (by decide : (4466015054+1)^5000≤2764801^7499) ha h
  · exact piece80 n (by omega) hb

private theorem piece82 (n : ℕ) (ha : 2560001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2764800
  · exact from_row Erdos142Nroot.rowvda3b28b7c2 (by decide : (4042343270+1)^5000≤2560001^7499) ha h
  · exact piece81 n (by omega) hb

private theorem piece83 (n : ℕ) (ha : 2432001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2560000
  · exact from_row Erdos142Nroot.rowva107f36700 (by decide : (3613343179+1)^5000≤2432001^7499) ha h
  · exact piece82 n (by omega) hb

private theorem piece84 (n : ℕ) (ha : 2304001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2432000
  · exact from_row Erdos142Nroot.rowvba8857dc64 (by decide : (3426171304+1)^5000≤2304001^7499) ha h
  · exact piece83 n (by omega) hb

private theorem piece85 (n : ℕ) (ha : 2240001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2304000
  · exact from_row Erdos142Nroot.rowvc2d31dfb68 (by decide : (3259796304+1)^5000≤2240001^7499) ha h
  · exact piece84 n (by omega) hb

private theorem piece86 (n : ℕ) (ha : 2176001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2240000
  · exact from_row Erdos142Nroot.rowv312e05bf64 (by decide : (3114218179+1)^5000≤2176001^7499) ha h
  · exact piece85 n (by omega) hb

private theorem piece87 (n : ℕ) (ha : 2112001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2176000
  · exact from_row Erdos142Nroot.rowv1b10c0ec14 (by decide : (3010233804+1)^5000≤2112001^7499) ha h
  · exact piece86 n (by omega) hb

private theorem piece88 (n : ℕ) (ha : 2048001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2112000
  · exact from_row Erdos142Nroot.rowv793e95379a (by decide : (2843858804+1)^5000≤2048001^7499) ha h
  · exact piece87 n (by omega) hb

private theorem piece89 (n : ℕ) (ha : 1920001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2048000
  · exact from_row Erdos142Nroot.rowv4e09b08fb2 (by decide : (2531905679+1)^5000≤1920001^7499) ha h
  · exact piece88 n (by omega) hb

private theorem piece90 (n : ℕ) (ha : 1792001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1920000
  · exact from_row Erdos142Nroot.rowva6c7b2f3a2 (by decide : (2365530679+1)^5000≤1792001^7499) ha h
  · exact piece89 n (by omega) hb

private theorem piece91 (n : ℕ) (ha : 1728001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1792000
  · exact from_row Erdos142Nroot.rowvc572fb6ee2 (by decide : (2157561929+1)^5000≤1728001^7499) ha h
  · exact piece90 n (by omega) hb

private theorem piece92 (n : ℕ) (ha : 1664001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1728000
  · exact from_row Erdos142Nroot.rowv17190adc99 (by decide : (2074374429+1)^5000≤1664001^7499) ha h
  · exact piece91 n (by omega) hb

private theorem piece93 (n : ℕ) (ha : 1587201≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1664000
  · exact from_row Erdos142Nroot.rowv343677eeae (by decide : (1970390054+1)^5000≤1587201^7499) ha h
  · exact piece92 n (by omega) hb

private theorem piece94 (n : ℕ) (ha : 1536001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1587200
  · exact from_row Erdos142Nroot.rowv4f0b75e9d5 (by decide : (1859599429+1)^5000≤1536001^7499) ha h
  · exact piece93 n (by omega) hb

private theorem piece95 (n : ℕ) (ha : 1472001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1536000
  · exact from_row Erdos142Nroot.rowvc1cda936ed (by decide : (1741624429+1)^5000≤1472001^7499) ha h
  · exact piece94 n (by omega) hb

private theorem piece96 (n : ℕ) (ha : 1433601≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1472000
  · exact from_row Erdos142Nroot.rowv32c4db8183 (by decide : (1700030679+1)^5000≤1433601^7499) ha h
  · exact piece95 n (by omega) hb

private theorem piece97 (n : ℕ) (ha : 1413441≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1433600
  · exact from_row Erdos142Nroot.rowva2a88fd739 (by decide : (1675661213+1)^5000≤1413441^7499) ha h
  · exact piece96 n (by omega) hb

private theorem piece98 (n : ℕ) (ha : 1408001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1413440
  · exact from_row newva655f7c6f3 (by decide : (1664371704+1)^5000≤1408001^7499) ha h
  · exact piece97 n (by omega) hb

private theorem piece99 (n : ℕ) (ha : 1382401≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1408000
  · exact from_row Erdos142Nroot.rowvd682ba58b9 (by decide : (1533655679+1)^5000≤1382401^7499) ha h
  · exact piece98 n (by omega) hb

private theorem piece100 (n : ℕ) (ha : 1313281≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1382400
  · exact from_row newv3169df3fb0 (by decide : (1395392645+1)^5000≤1313281^7499) ha h
  · exact piece99 n (by omega) hb

private theorem piece101 (n : ℕ) (ha : 1216001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1313280
  · exact from_row newv1da42a311f (by decide : (1334432570+1)^5000≤1216001^7499) ha h
  · exact piece100 n (by omega) hb

private theorem piece102 (n : ℕ) (ha : 1152001≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1216000
  · exact from_row newv06e925660d (by decide : (1200905679+1)^5000≤1152001^7499) ha h
  · exact piece101 n (by omega) hb

private theorem piece103 (n : ℕ) (ha : 1088641≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1152000
  · exact from_row newv2483e952a2 (by decide : (1117718179+1)^5000≤1088641^7499) ha h
  · exact piece102 n (by omega) hb

private theorem piece104 (n : ℕ) (ha : 1071361≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1088640
  · exact from_row newv1e0d8228c2 (by decide : (1093800695+1)^5000≤1071361^7499) ha h
  · exact piece103 n (by omega) hb

private theorem piece105 (n : ℕ) (ha : 1014192≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1071360
  · exact from_row newv3595ed6a6a (by decide : (1012520595+1)^5000≤1014192^7499) ha h
  · exact piece104 n (by omega) hb

private theorem piece106 (n : ℕ) (ha : 895168≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1014191
  · exact from_row Erdos142Nroot.rowv14deef2def (by decide : (844629090+1)^5000≤895168^7499) ha h
  · exact piece105 n (by omega) hb

private theorem piece107 (n : ℕ) (ha : 893534≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤895167
  · exact from_row newv1b17393f2b (by decide : (743342893+1)^5000≤893534^7499) ha h
  · exact piece106 n (by omega) hb

private theorem piece108 (n : ℕ) (ha : 821802≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤893533
  · exact from_row Erdos142Nroot.rowvb32a076a8b (by decide : (742963422+1)^5000≤821802^7499) ha h
  · exact piece107 n (by omega) hb

private theorem piece109 (n : ℕ) (ha : 820311≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤821801
  · exact from_row newv3c5ac86c18 (by decide : (657440575+1)^5000≤820311^7499) ha h
  · exact piece108 n (by omega) hb

private theorem piece110 (n : ℕ) (ha : 757222≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤820310
  · exact from_row Erdos142Nroot.rowv69f022ad4a (by decide : (657141508+1)^5000≤757222^7499) ha h
  · exact piece109 n (by omega) hb

private theorem piece111 (n : ℕ) (ha : 755857≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤757221
  · exact from_row newv7103142ea6 (by decide : (611060547+1)^5000≤755857^7499) ha h
  · exact piece110 n (by omega) hb

private theorem piece112 (n : ℕ) (ha : 721340≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤755856
  · exact from_row Erdos142Nroot.rowv6c30f50162 (by decide : (610995610+1)^5000≤721340^7499) ha h
  · exact piece111 n (by omega) hb

private theorem piece113 (n : ℕ) (ha : 720044≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤721339
  · exact from_row newv2df2444224 (by decide : (558612535+1)^5000≤720044^7499) ha h
  · exact piece112 n (by omega) hb

private theorem piece114 (n : ℕ) (ha : 679456≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤720043
  · exact from_row Erdos142Nroot.rowv3f4fb5f27f (by decide : (558566528+1)^5000≤679456^7499) ha h
  · exact piece113 n (by omega) hb

private theorem piece115 (n : ℕ) (ha : 678240≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤679455
  · exact from_row newv831c532f35 (by decide : (507391972+1)^5000≤678240^7499) ha h
  · exact piece114 n (by omega) hb

private theorem piece116 (n : ℕ) (ha : 637200≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤678239
  · exact from_row Erdos142Nroot.rowv33c2108ec1 (by decide : (507284776+1)^5000≤637200^7499) ha h
  · exact piece115 n (by omega) hb

private theorem piece117 (n : ℕ) (ha : 636065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤637199
  · exact from_row newv125082894c (by decide : (474298278+1)^5000≤636065^7499) ha h
  · exact piece116 n (by omega) hb

private theorem piece118 (n : ℕ) (ha : 609210≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤636064
  · exact from_row Erdos142Nroot.rowv550e41f6e2 (by decide : (474234652+1)^5000≤609210^7499) ha h
  · exact piece117 n (by omega) hb

private theorem piece119 (n : ℕ) (ha : 608129≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤609209
  · exact from_row newv5beb3aabb0 (by decide : (444210497+1)^5000≤608129^7499) ha h
  · exact piece118 n (by omega) hb

private theorem piece120 (n : ℕ) (ha : 583089≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤608128
  · exact from_row Erdos142Nroot.rowv51aec49f2a (by decide : (444066596+1)^5000≤583089^7499) ha h
  · exact piece119 n (by omega) hb

private theorem piece121 (n : ℕ) (ha : 582057≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤583088
  · exact from_row newv5e756916f8 (by decide : (410679271+1)^5000≤582057^7499) ha h
  · exact piece120 n (by omega) hb

private theorem piece122 (n : ℕ) (ha : 553348≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤582056
  · exact from_row Erdos142Nroot.rowv1de5ab5689 (by decide : (410532985+1)^5000≤553348^7499) ha h
  · exact piece121 n (by omega) hb

private theorem piece123 (n : ℕ) (ha : 552373≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤553347
  · exact from_row newva43c0d5302 (by decide : (400858823+1)^5000≤552373^7499) ha h
  · exact piece122 n (by omega) hb

private theorem piece124 (n : ℕ) (ha : 534778≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤552372
  · exact from_row Erdos142Nroot.rowvfb6ce51719 (by decide : (390044047+1)^5000≤534778^7499) ha h
  · exact piece123 n (by omega) hb

private theorem piece125 (n : ℕ) (ha : 533838≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤534777
  · exact from_row newv0f6bc29a05 (by decide : (361844802+1)^5000≤533838^7499) ha h
  · exact piece124 n (by omega) hb

private theorem piece126 (n : ℕ) (ha : 507532≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤533837
  · exact from_row Erdos142Nroot.rowva89684eb8e (by decide : (360622741+1)^5000≤507532^7499) ha h
  · exact piece125 n (by omega) hb

private theorem piece127 (n : ℕ) (ha : 506644≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤507531
  · exact from_row newvf5fc007a3c (by decide : (285038913+1)^5000≤506644^7499) ha h
  · exact piece126 n (by omega) hb

private theorem piece128 (n : ℕ) (ha : 433277≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤506643
  · exact from_row Erdos142Nroot.rowvf318328812 (by decide : (284459453+1)^5000≤433277^7499) ha h
  · exact piece127 n (by omega) hb

private theorem piece129 (n : ℕ) (ha : 432528≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤433276
  · exact from_row newv11f5aa8a59 (by decide : (260190606+1)^5000≤432528^7499) ha h
  · exact piece128 n (by omega) hb

private theorem piece130 (n : ℕ) (ha : 408238≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤432527
  · exact from_row Erdos142Nroot.rowv0196279168 (by decide : (260164318+1)^5000≤408238^7499) ha h
  · exact piece129 n (by omega) hb

private theorem piece131 (n : ℕ) (ha : 407536≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤408237
  · exact from_row newv08d5c41afe (by decide : (240415361+1)^5000≤407536^7499) ha h
  · exact piece130 n (by omega) hb

private theorem piece132 (n : ℕ) (ha : 386772≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤407535
  · exact from_row Erdos142Nroot.rowv15e6162d34 (by decide : (239918853+1)^5000≤386772^7499) ha h
  · exact piece131 n (by omega) hb

private theorem piece133 (n : ℕ) (ha : 386109≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤386771
  · exact from_row newv0c51c08551 (by decide : (205887863+1)^5000≤386109^7499) ha h
  · exact piece132 n (by omega) hb

private theorem piece134 (n : ℕ) (ha : 349242≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤386108
  · exact from_row Erdos142Nroot.rowv4d6d9d1e1b (by decide : (205864305+1)^5000≤349242^7499) ha h
  · exact piece133 n (by omega) hb

private theorem piece135 (n : ℕ) (ha : 348649≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤349241
  · exact from_row newv7c4b82af3c (by decide : (185217450+1)^5000≤348649^7499) ha h
  · exact piece134 n (by omega) hb

private theorem piece136 (n : ℕ) (ha : 324994≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤348648
  · exact from_row Erdos142Nroot.rowve117300436 (by decide : (184803045+1)^5000≤324994^7499) ha h
  · exact piece135 n (by omega) hb

private theorem piece137 (n : ℕ) (ha : 324444≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤324993
  · exact from_row newvb20240cf94 (by decide : (173940689+1)^5000≤324444^7499) ha h
  · exact piece136 n (by omega) hb

private theorem piece138 (n : ℕ) (ha : 311993≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤324443
  · exact from_row Erdos142Nroot.rowv48d20af105 (by decide : (173826678+1)^5000≤311993^7499) ha h
  · exact piece137 n (by omega) hb

private theorem piece139 (n : ℕ) (ha : 311467≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤311992
  · exact from_row newv9fb98fa921 (by decide : (167005172+1)^5000≤311467^7499) ha h
  · exact piece138 n (by omega) hb

private theorem piece140 (n : ℕ) (ha : 303752≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤311466
  · exact from_row Erdos142Nroot.rowvd03080c416 (by decide : (166986718+1)^5000≤303752^7499) ha h
  · exact piece139 n (by omega) hb

private theorem piece141 (n : ℕ) (ha : 303242≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤303751
  · exact from_row newvef23cc961f (by decide : (152522840+1)^5000≤303242^7499) ha h
  · exact piece140 n (by omega) hb

private theorem piece142 (n : ℕ) (ha : 285922≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤303241
  · exact from_row Erdos142Nroot.rowvc94bf48ce2 (by decide : (152503175+1)^5000≤285922^7499) ha h
  · exact piece141 n (by omega) hb

private theorem piece143 (n : ℕ) (ha : 285443≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤285921
  · exact from_row newvc27bfb95e3 (by decide : (139715675+1)^5000≤285443^7499) ha h
  · exact piece142 n (by omega) hb

private theorem piece144 (n : ℕ) (ha : 269685≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤285442
  · exact from_row Erdos142Nroot.rowv0bae77d6e9 (by decide : (139700551+1)^5000≤269685^7499) ha h
  · exact piece143 n (by omega) hb

private theorem piece145 (n : ℕ) (ha : 269236≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤269684
  · exact from_row newv967a27fb7a (by decide : (129524777+1)^5000≤269236^7499) ha h
  · exact piece144 n (by omega) hb

private theorem piece146 (n : ℕ) (ha : 256361≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤269235
  · exact from_row Erdos142Nroot.rowv0622220057 (by decide : (129477849+1)^5000≤256361^7499) ha h
  · exact piece145 n (by omega) hb

private theorem piece147 (n : ℕ) (ha : 255936≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤256360
  · exact from_row newvce83ab5e25 (by decide : (106564079+1)^5000≤255936^7499) ha h
  · exact piece146 n (by omega) hb

private theorem piece148 (n : ℕ) (ha : 213879≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤255935
  · exact from_row Erdos142Nroot.rowva5a9fa6329 (by decide : (98669778+1)^5000≤213879^7499) ha h
  · exact piece147 n (by omega) hb

private theorem piece149 (n : ℕ) (ha : 213529≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤213878
  · exact from_row newv56bd97849a (by decide : (87154019+1)^5000≤213529^7499) ha h
  · exact piece148 n (by omega) hb

private theorem piece150 (n : ℕ) (ha : 196878≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤213528
  · exact from_row Erdos142Nroot.rowvdfde050593 (by decide : (87143395+1)^5000≤196878^7499) ha h
  · exact piece149 n (by omega) hb

private theorem piece151 (n : ℕ) (ha : 196558≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤196877
  · exact from_row newvc3f7e78ff2 (by decide : (71541711+1)^5000≤196558^7499) ha h
  · exact piece150 n (by omega) hb

private theorem piece152 (n : ℕ) (ha : 171590≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤196557
  · exact from_row Erdos142Nroot.rowvf906c40bf1 (by decide : (70907011+1)^5000≤171590^7499) ha h
  · exact piece151 n (by omega) hb

private theorem piece153 (n : ℕ) (ha : 171314≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤171589
  · exact from_row newv92d488b92f (by decide : (61115032+1)^5000≤171314^7499) ha h
  · exact piece152 n (by omega) hb

private theorem piece154 (n : ℕ) (ha : 155388≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤171313
  · exact from_row Erdos142Nroot.rowv9d5f4bf4e2 (by decide : (61105989+1)^5000≤155388^7499) ha h
  · exact piece153 n (by omega) hb

private theorem piece155 (n : ℕ) (ha : 155140≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤155387
  · exact from_row newva5f5755396 (by decide : (56041273+1)^5000≤155140^7499) ha h
  · exact piece154 n (by omega) hb

private theorem piece156 (n : ℕ) (ha : 145975≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤155139
  · exact from_row Erdos142Nroot.rowvef0b18249b (by decide : (55639185+1)^5000≤145975^7499) ha h
  · exact piece155 n (by omega) hb

private theorem piece157 (n : ℕ) (ha : 145743≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤145974
  · exact from_row newvbcedd4aa5f (by decide : (50354752+1)^5000≤145743^7499) ha h
  · exact piece156 n (by omega) hb

private theorem piece158 (n : ℕ) (ha : 136562≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤145742
  · exact from_row Erdos142Nroot.rowv9742219369 (by decide : (50346273+1)^5000≤136562^7499) ha h
  · exact piece157 n (by omega) hb

private theorem piece159 (n : ℕ) (ha : 136347≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤136561
  · exact from_row newv57c1b552e6 (by decide : (43417290+1)^5000≤136347^7499) ha h
  · exact piece158 n (by omega) hb

private theorem piece160 (n : ℕ) (ha : 123599≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤136346
  · exact from_row Erdos142Nroot.rowv7a80f99966 (by decide : (43351188+1)^5000≤123599^7499) ha h
  · exact piece159 n (by omega) hb

private theorem piece161 (n : ℕ) (ha : 123406≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤123598
  · exact from_row newvccf24c6d8a (by decide : (35478219+1)^5000≤123406^7499) ha h
  · exact piece160 n (by omega) hb

private theorem piece162 (n : ℕ) (ha : 108125≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤123405
  · exact from_row Erdos142Nroot.rowvaf5f00e3f0 (by decide : (35471436+1)^5000≤108125^7499) ha h
  · exact piece161 n (by omega) hb

private theorem piece163 (n : ℕ) (ha : 107958≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤108124
  · exact from_row newveaec03c52d (by decide : (30481004+1)^5000≤107958^7499) ha h
  · exact piece162 n (by omega) hb

private theorem piece164 (n : ℕ) (ha : 97502≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤107957
  · exact from_row Erdos142Nroot.rowvce81527f7d (by decide : (30375311+1)^5000≤97502^7499) ha h
  · exact piece163 n (by omega) hb

private theorem piece165 (n : ℕ) (ha : 97353≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤97501
  · exact from_row newv3a390b0638 (by decide : (25085322+1)^5000≤97353^7499) ha h
  · exact piece164 n (by omega) hb

private theorem piece166 (n : ℕ) (ha : 85807≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤97352
  · exact from_row Erdos142Nroot.rowvf455b03fce (by decide : (25078222+1)^5000≤85807^7499) ha h
  · exact piece165 n (by omega) hb

private theorem piece167 (n : ℕ) (ha : 85678≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤85806
  · exact from_row newv1f8803ce72 (by decide : (21585587+1)^5000≤85678^7499) ha h
  · exact piece166 n (by omega) hb

private theorem piece168 (n : ℕ) (ha : 77629≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤85677
  · exact from_row Erdos142Nroot.rowva3fcaa830d (by decide : (21580261+1)^5000≤77629^7499) ha h
  · exact piece167 n (by omega) hb

private theorem piece169 (n : ℕ) (ha : 77513≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤77628
  · exact from_row newva22149ae8e (by decide : (19159930+1)^5000≤77513^7499) ha h
  · exact piece168 n (by omega) hb

private theorem piece170 (n : ℕ) (ha : 71700≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤77512
  · exact from_row Erdos142Nroot.rowv8075caf8ce (by decide : (19155822+1)^5000≤71700^7499) ha h
  · exact piece169 n (by omega) hb

private theorem piece171 (n : ℕ) (ha : 71593≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤71699
  · exact from_row newvfe4ffbf744 (by decide : (17136435+1)^5000≤71593^7499) ha h
  · exact piece170 n (by omega) hb

private theorem piece172 (n : ℕ) (ha : 66545≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤71592
  · exact from_row Erdos142Nroot.rowvc5faee36e5 (by decide : (17127972+1)^5000≤66545^7499) ha h
  · exact piece171 n (by omega) hb

private theorem piece173 (n : ℕ) (ha : 66447≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤66544
  · exact from_row newv721999e74c (by decide : (14416604+1)^5000≤66447^7499) ha h
  · exact piece172 n (by omega) hb

private theorem piece174 (n : ℕ) (ha : 59306≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤66446
  · exact from_row Erdos142Nroot.rowv4ef717ee2b (by decide : (14410621+1)^5000≤59306^7499) ha h
  · exact piece173 n (by omega) hb

private theorem piece175 (n : ℕ) (ha : 59219≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59305
  · exact from_row newv6ac9bc658b (by decide : (12403442+1)^5000≤59219^7499) ha h
  · exact piece174 n (by omega) hb

private theorem piece176 (n : ℕ) (ha : 53659≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59218
  · exact from_row Erdos142Nroot.rowv8a77256c7f (by decide : (12402582+1)^5000≤53659^7499) ha h
  · exact piece175 n (by omega) hb

private theorem piece177 (n : ℕ) (ha : 53581≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤53658
  · exact from_row newvc24c90dcbb (by decide : (10750348+1)^5000≤53581^7499) ha h
  · exact piece176 n (by omega) hb

private theorem piece178 (n : ℕ) (ha : 48777≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤53580
  · exact from_row Erdos142Nroot.rowvb0ed21604d (by decide : (10749253+1)^5000≤48777^7499) ha h
  · exact piece177 n (by omega) hb

private theorem piece179 (n : ℕ) (ha : 48707≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤48776
  · exact from_row newve713bb793d (by decide : (9099810+1)^5000≤48707^7499) ha h
  · exact piece178 n (by omega) hb

private theorem piece180 (n : ℕ) (ha : 43643≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤48706
  · exact from_row Erdos142Nroot.rowvc0a15e0a60 (by decide : (9097668+1)^5000≤43643^7499) ha h
  · exact piece179 n (by omega) hb

private theorem piece181 (n : ℕ) (ha : 43580≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤43642
  · exact from_row newv88d6f7158f (by decide : (7801201+1)^5000≤43580^7499) ha h
  · exact piece180 n (by omega) hb

private theorem piece182 (n : ℕ) (ha : 39384≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤43579
  · exact from_row Erdos142Nroot.rowv5c6362f5fb (by decide : (7799360+1)^5000≤39384^7499) ha h
  · exact piece181 n (by omega) hb

private theorem piece183 (n : ℕ) (ha : 39329≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤39383
  · exact from_row newv0f7c6f33fc (by decide : (6738975+1)^5000≤39329^7499) ha h
  · exact piece182 n (by omega) hb

private theorem piece184 (n : ℕ) (ha : 35724≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤39328
  · exact from_row Erdos142Nroot.rowve635133111 (by decide : (6737795+1)^5000≤35724^7499) ha h
  · exact piece183 n (by omega) hb

private theorem piece185 (n : ℕ) (ha : 35674≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤35723
  · exact from_row newva38f55a237 (by decide : (6064853+1)^5000≤35674^7499) ha h
  · exact piece184 n (by omega) hb

private theorem piece186 (n : ℕ) (ha : 33294≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤35673
  · exact from_row Erdos142Nroot.rowv9f84145928 (by decide : (6062264+1)^5000≤33294^7499) ha h
  · exact piece185 n (by omega) hb

private theorem piece187 (n : ℕ) (ha : 33248≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤33293
  · exact from_row newvb8c5b8f0f4 (by decide : (4970392+1)^5000≤33248^7499) ha h
  · exact piece186 n (by omega) hb

private theorem piece188 (n : ℕ) (ha : 29025≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤33247
  · exact from_row Erdos142Nroot.rowv868702953a (by decide : (4934520+1)^5000≤29025^7499) ha h
  · exact piece187 n (by omega) hb

private theorem piece189 (n : ℕ) (ha : 28985≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤29024
  · exact from_row newv9d50ccd9c8 (by decide : (4314032+1)^5000≤28985^7499) ha h
  · exact piece188 n (by omega) hb

private theorem piece190 (n : ℕ) (ha : 26536≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤28984
  · exact from_row Erdos142Nroot.rowv579a276fc4 (by decide : (4313757+1)^5000≤26536^7499) ha h
  · exact piece189 n (by omega) hb

private theorem piece191 (n : ℕ) (ha : 26500≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26535
  · exact from_row newv11ef706d76 (by decide : (3646839+1)^5000≤26500^7499) ha h
  · exact piece190 n (by omega) hb

private theorem piece192 (n : ℕ) (ha : 23721≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤26499
  · exact from_row Erdos142Nroot.rowv8e51a1eebe (by decide : (3646038+1)^5000≤23721^7499) ha h
  · exact piece191 n (by omega) hb

private theorem piece193 (n : ℕ) (ha : 23690≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23720
  · exact from_row newv4d6f48429d (by decide : (2994679+1)^5000≤23690^7499) ha h
  · exact piece192 n (by omega) hb

private theorem piece194 (n : ℕ) (ha : 20803≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23689
  · exact from_row Erdos142Nroot.rowv037a5a96aa (by decide : (2994505+1)^5000≤20803^7499) ha h
  · exact piece193 n (by omega) hb

private theorem piece195 (n : ℕ) (ha : 20776≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20802
  · exact from_row newv17676891ea (by decide : (2646876+1)^5000≤20776^7499) ha h
  · exact piece194 n (by omega) hb

private theorem piece196 (n : ℕ) (ha : 17952≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤20775
  · exact from_row Erdos142Nroot.rowv6baa8c8571 (by decide : (2400528+1)^5000≤17952^7499) ha h
  · exact piece195 n (by omega) hb

private theorem piece197 (n : ℕ) (ha : 16050≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤17951
  · exact from_row newvd74e73b310 (by decide : (2029365+1)^5000≤16050^7499) ha h
  · exact piece196 n (by omega) hb

private theorem piece198 (n : ℕ) (ha : 16029≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16049
  · exact from_row newv703a3f727e (by decide : (1760030+1)^5000≤16029^7499) ha h
  · exact piece197 n (by omega) hb

private theorem piece199 (n : ℕ) (ha : 14583≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤16028
  · exact from_row Erdos142Nroot.rowvfc476f9702 (by decide : (1757655+1)^5000≤14583^7499) ha h
  · exact piece198 n (by omega) hb

private theorem piece200 (n : ℕ) (ha : 14565≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14582
  · exact from_row newv7d7d0a1a30 (by decide : (1493449+1)^5000≤14565^7499) ha h
  · exact piece199 n (by omega) hb

private theorem piece201 (n : ℕ) (ha : 13082≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14564
  · exact from_row Erdos142Nroot.rowva49eaf90c9 (by decide : (1493280+1)^5000≤13082^7499) ha h
  · exact piece200 n (by omega) hb

private theorem piece202 (n : ℕ) (ha : 13065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13081
  · exact from_row newv79d9390b5e (by decide : (1288938+1)^5000≤13065^7499) ha h
  · exact piece201 n (by omega) hb

private theorem piece203 (n : ℕ) (ha : 11858≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤13064
  · exact from_row Erdos142Nroot.rowvc53e58b73b (by decide : (1288691+1)^5000≤11858^7499) ha h
  · exact piece202 n (by omega) hb

private theorem piece204 (n : ℕ) (ha : 11843≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11857
  · exact from_row newvc6e54dde27 (by decide : (1004377+1)^5000≤11843^7499) ha h
  · exact piece203 n (by omega) hb

private theorem piece205 (n : ℕ) (ha : 10041≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤11842
  · exact from_row Erdos142Nroot.rowve34f1ece85 (by decide : (1004301+1)^5000≤10041^7499) ha h
  · exact piece204 n (by omega) hb

private theorem piece206 (n : ℕ) (ha : 8667≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10040
  · exact from_row newv905d10679d (by decide : (805404+1)^5000≤8667^7499) ha h
  · exact piece205 n (by omega) hb

private theorem piece207 (n : ℕ) (ha : 7677≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8666
  · exact from_row newvd3e3174fba (by decide : (671393+1)^5000≤7677^7499) ha h
  · exact piece206 n (by omega) hb

private theorem piece208 (n : ℕ) (ha : 7667≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7676
  · exact from_row newv050f5697be (by decide : (556589+1)^5000≤7667^7499) ha h
  · exact piece207 n (by omega) hb

private theorem piece209 (n : ℕ) (ha : 6774≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤7666
  · exact from_row Erdos142Nroot.rowv8034244e84 (by decide : (556538+1)^5000≤6774^7499) ha h
  · exact piece208 n (by omega) hb

private theorem piece210 (n : ℕ) (ha : 6766≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6773
  · exact from_row newvbd559a7bc7 (by decide : (471570+1)^5000≤6766^7499) ha h
  · exact piece209 n (by omega) hb

private theorem piece211 (n : ℕ) (ha : 6065≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6765
  · exact from_row Erdos142Nroot.rowv1f79f191cd (by decide : (471392+1)^5000≤6065^7499) ha h
  · exact piece210 n (by omega) hb

private theorem piece212 (n : ℕ) (ha : 4906≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤6064
  · exact from_row newv998ba0a6e5 (by decide : (343032+1)^5000≤4906^7499) ha h
  · exact piece211 n (by omega) hb

private theorem piece213 (n : ℕ) (ha : 4900≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4905
  · exact from_row newv4261f75ada (by decide : (257792+1)^5000≤4900^7499) ha h
  · exact piece212 n (by omega) hb

private theorem piece214 (n : ℕ) (ha : 4055≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4899
  · exact from_row Erdos142Nroot.rowv81cef8ee90 (by decide : (257760+1)^5000≤4055^7499) ha h
  · exact piece213 n (by omega) hb

private theorem piece215 (n : ℕ) (ha : 3548≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4054
  · exact from_row newv157e39cec6 (by decide : (210977+1)^5000≤3548^7499) ha h
  · exact piece214 n (by omega) hb

private theorem piece216 (n : ℕ) (ha : 3204≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3547
  · exact from_row newv8c8d2d973f (by decide : (181039+1)^5000≤3204^7499) ha h
  · exact piece215 n (by omega) hb

private theorem piece217 (n : ℕ) (ha : 3201≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3203
  · exact from_row newv6b05720a0a (by decide : (150703+1)^5000≤3201^7499) ha h
  · exact piece216 n (by omega) hb

private theorem piece218 (n : ℕ) (ha : 2595≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤3200
  · exact from_row Erdos142Nroot.rowve40fbf654c (by decide : (131929+1)^5000≤2595^7499) ha h
  · exact piece217 n (by omega) hb

private theorem piece219 (n : ℕ) (ha : 2592≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2594
  · exact from_row newva091ee14d2 (by decide : (105218+1)^5000≤2592^7499) ha h
  · exact piece218 n (by omega) hb

private theorem piece220 (n : ℕ) (ha : 2231≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2591
  · exact from_row Erdos142Nroot.rowvae24ab7c55 (by decide : (105190+1)^5000≤2231^7499) ha h
  · exact piece219 n (by omega) hb

private theorem piece221 (n : ℕ) (ha : 1891≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2230
  · exact from_row newv41becae960 (by decide : (82083+1)^5000≤1891^7499) ha h
  · exact piece220 n (by omega) hb

private theorem piece222 (n : ℕ) (ha : 1652≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1890
  · exact from_row newvaa48c10373 (by decide : (67000+1)^5000≤1652^7499) ha h
  · exact piece221 n (by omega) hb

private theorem piece223 (n : ℕ) (ha : 1404≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1651
  · exact from_row newv36206473e3 (by decide : (52514+1)^5000≤1404^7499) ha h
  · exact piece222 n (by omega) hb

private theorem piece224 (n : ℕ) (ha : 1227≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1403
  · exact from_row newv96f7c2d52d (by decide : (42903+1)^5000≤1227^7499) ha h
  · exact piece223 n (by omega) hb

private theorem piece225 (n : ℕ) (ha : 1033≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1226
  · exact from_row newvfca9b5f23f (by decide : (33118+1)^5000≤1033^7499) ha h
  · exact piece224 n (by omega) hb

private theorem piece226 (n : ℕ) (ha : 879≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1032
  · exact from_row newv03b36946b5 (by decide : (25997+1)^5000≤879^7499) ha h
  · exact piece225 n (by omega) hb

private theorem piece227 (n : ℕ) (ha : 878≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤878
  · exact from_row newvb6faae32be (by decide : (20269+1)^5000≤878^7499) ha h
  · exact piece226 n (by omega) hb

private theorem piece228 (n : ℕ) (ha : 744≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤877
  · exact from_row Erdos142Nroot.rowv0bf040b83e (by decide : (20261+1)^5000≤744^7499) ha h
  · exact piece227 n (by omega) hb

private theorem piece229 (n : ℕ) (ha : 630≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤743
  · exact from_row Erdos142Nroot.rowv34e5366707 (by decide : (15775+1)^5000≤630^7499) ha h
  · exact piece228 n (by omega) hb

private theorem piece230 (n : ℕ) (ha : 500≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤629
  · exact from_row Erdos142Nroot.rowvb380df417d (by decide : (11132+1)^5000≤500^7499) ha h
  · exact piece229 n (by omega) hb

private theorem piece231 (n : ℕ) (ha : 408≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤499
  · exact from_row newvb871909a76 (by decide : (8218+1)^5000≤408^7499) ha h
  · exact piece230 n (by omega) hb

private theorem piece232 (n : ℕ) (ha : 363≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤407
  · exact from_row newvf0f99f3ca6 (by decide : (6893+1)^5000≤363^7499) ha h
  · exact piece231 n (by omega) hb

private theorem piece233 (n : ℕ) (ha : 309≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤362
  · exact from_row Erdos142Nroot.rowva35e6362d2 (by decide : (5418+1)^5000≤309^7499) ha h
  · exact piece232 n (by omega) hb

private theorem piece234 (n : ℕ) (ha : 240≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤308
  · exact from_row Erdos142Nroot.rowvf6556f0a4a (by decide : (3705+1)^5000≤240^7499) ha h
  · exact piece233 n (by omega) hb

private theorem piece235 (n : ℕ) (ha : 195≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤239
  · exact from_row Erdos142Nroot.rowv7cc57f0d51 (by decide : (2708+1)^5000≤195^7499) ha h
  · exact piece234 n (by omega) hb

private theorem piece236 (n : ℕ) (ha : 170≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤194
  · exact from_row Erdos142Nroot.rowv10a7cb594e (by decide : (2206+1)^5000≤170^7499) ha h
  · exact piece235 n (by omega) hb

private theorem piece237 (n : ℕ) (ha : 147≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤169
  · exact from_row Erdos142Nroot.rowv0c0175c6fd (by decide : (1776+1)^5000≤147^7499) ha h
  · exact piece236 n (by omega) hb

private theorem piece238 (n : ℕ) (ha : 115≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤146
  · exact from_row seed146 (by decide : (1218+1)^5000≤115^7499) ha h
  · exact piece237 n (by omega) hb

private theorem piece239 (n : ℕ) (ha : 91≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤114
  · exact from_row seed114 (by decide : (863+1)^5000≤91^7499) ha h
  · exact piece238 n (by omega) hb

private theorem piece240 (n : ℕ) (ha : 77≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤90
  · exact from_row seed90 (by decide : (662+1)^5000≤77^7499) ha h
  · exact piece239 n (by omega) hb

private theorem piece241 (n : ℕ) (ha : 60≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤76
  · exact from_row seed76 (by decide : (456+1)^5000≤60^7499) ha h
  · exact piece240 n (by omega) hb

private theorem piece242 (n : ℕ) (ha : 48≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤59
  · exact from_row seed59 (by decide : (323+1)^5000≤48^7499) ha h
  · exact piece241 n (by omega) hb

private theorem piece243 (n : ℕ) (ha : 39≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤47
  · exact from_row seed47 (by decide : (238+1)^5000≤39^7499) ha h
  · exact piece242 n (by omega) hb

private theorem piece244 (n : ℕ) (ha : 31≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤38
  · exact from_row seed38 (by decide : (164+1)^5000≤31^7499) ha h
  · exact piece243 n (by omega) hb

private theorem piece245 (n : ℕ) (ha : 24≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤30
  · exact from_row seed30 (by decide : (113+1)^5000≤24^7499) ha h
  · exact piece244 n (by omega) hb

private theorem piece246 (n : ℕ) (ha : 19≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤23
  · exact from_row seed23 (by decide : (81+1)^5000≤19^7499) ha h
  · exact piece245 n (by omega) hb

private theorem piece247 (n : ℕ) (ha : 15≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤18
  · exact from_row seed18 (by decide : (53+1)^5000≤15^7499) ha h
  · exact piece246 n (by omega) hb

private theorem piece248 (n : ℕ) (ha : 11≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤14
  · exact from_row seed14 (by decide : (35+1)^5000≤11^7499) ha h
  · exact piece247 n (by omega) hb

private theorem piece249 (n : ℕ) (ha : 9≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤10
  · exact from_row seed10 (by decide : (23+1)^5000≤9^7499) ha h
  · exact piece248 n (by omega) hb

private theorem piece250 (n : ℕ) (ha : 6≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤8
  · exact from_row seed8 (by decide : (13+1)^5000≤6^7499) ha h
  · exact piece249 n (by omega) hb

private theorem piece251 (n : ℕ) (ha : 5≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤5
  · exact from_row seed5 (by decide : (8+1)^5000≤5^7499) ha h
  · exact piece250 n (by omega) hb

private theorem piece252 (n : ℕ) (ha : 3≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤4
  · exact from_row seed4 (by decide : (4+1)^5000≤3^7499) ha h
  · exact piece251 n (by omega) hb

private theorem piece253 (n : ℕ) (ha : 2≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤2
  · exact from_row seed2 (by decide : (1+1)^5000≤2^7499) ha h
  · exact piece252 n (by omega) hb

private theorem piece254 (n : ℕ) (ha : 1≤n) (hb : n≤2409308504186880) : Bound n := by
  by_cases h : n≤1
  · exact from_row seed1 (by decide : (0+1)^5000≤1^7499) ha h
  · exact piece253 n (by omega) hb

theorem finite_bound (n : ℕ) (hn : 1≤n) (hi : n≤2409308504186880) : Bound n := piece254 n hn hi
end Erdos142Power
