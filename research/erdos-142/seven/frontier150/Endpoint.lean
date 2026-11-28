import Seven

namespace Erdos142Seven.Frontier150
open Erdos142Seven

set_option maxRecDepth 8000

/-- Bit i of each integer records membership of i in the interval [1,N]. -/
theorem lower150 : 111 ≤ r 7 150 :=
  numeric_lower 150 2499066284034157264593784513402887436977028990 111 (by decide) (by decide)

theorem lower151 : 112 ≤ r 7 151 :=
  numeric_lower 151 5353561669446077026710356452301877709742522238 112 (by decide) (by decide)

theorem exact151 (h : r 7 150 ≤ 111) (hsmall : r 7 1 ≤ 1) :
    r 7 151 = 112 :=
  exact_from_split 151 150 1 111 1 rfl h hsmall lower151

theorem lower152 : 113 ≤ r 7 152 :=
  numeric_lower 152 11062552440269916550943500330099858255273508734 113 (by decide) (by decide)

theorem exact152 (h : r 7 150 ≤ 111) (hsmall : r 7 2 ≤ 2) :
    r 7 152 = 113 :=
  exact_from_split 152 150 2 111 2 rfl h hsmall lower152

theorem lower153 : 114 ≤ r 7 153 :=
  numeric_lower 153 22480533981917595599409788085695819346335481726 114 (by decide) (by decide)

theorem exact153 (h : r 7 150 ≤ 111) (hsmall : r 7 3 ≤ 3) :
    r 7 153 = 114 :=
  exact_from_split 153 150 3 111 3 rfl h hsmall lower153

theorem lower157 : 117 ≤ r 7 157 :=
  numeric_lower 157 342184017148052608956465845242382729896070725502 117 (by decide) (by decide)

theorem exact157 (h : r 7 150 ≤ 111) (hsmall : r 7 7 ≤ 6) :
    r 7 157 = 117 :=
  exact_from_split 157 150 7 111 6 rfl h hsmall lower157

theorem lower158 : 118 ≤ r 7 158 :=
  numeric_lower 158 707559426480778338507387053421453484810053861246 118 (by decide) (by decide)

theorem exact158 (h : r 7 150 ≤ 111) (hsmall : r 7 8 ≤ 7) :
    r 7 158 = 118 :=
  exact_from_split 158 150 8 111 7 rfl h hsmall lower158

theorem lower159 : 119 ≤ r 7 159 :=
  numeric_lower 159 1438310245146229797609229469779594994638020132734 119 (by decide) (by decide)

theorem exact159 (h : r 7 150 ≤ 111) (hsmall : r 7 9 ≤ 8) :
    r 7 159 = 119 :=
  exact_from_split 159 150 9 111 8 rfl h hsmall lower159

theorem lower160 : 120 ≤ r 7 160 :=
  numeric_lower 160 2899811882477132715812914302495878014293952675710 120 (by decide) (by decide)

theorem exact160 (h : r 7 150 ≤ 111) (hsmall : r 7 10 ≤ 9) :
    r 7 160 = 120 :=
  exact_from_split 160 150 10 111 9 rfl h hsmall lower160

theorem lower164 : 123 ≤ r 7 164 :=
  numeric_lower 164 43821857727742414425516089618551802564660063879038 123 (by decide) (by decide)

theorem exact164 (h : r 7 150 ≤ 111) (hsmall : r 7 14 ≤ 12) :
    r 7 164 = 123 :=
  exact_from_split 164 150 14 111 12 rfl h hsmall lower164

theorem lower165 : 124 ≤ r 7 165 :=
  numeric_lower 165 90589910122331307808034004265472859193649905254270 124 (by decide) (by decide)

theorem exact165 (h : r 7 150 ≤ 111) (hsmall : r 7 15 ≤ 13) :
    r 7 165 = 124 :=
  exact_from_split 165 150 15 111 13 rfl h hsmall lower165

theorem lower166 : 125 ≤ r 7 166 :=
  numeric_lower 166 184126014911509094573069833559314972451629588004734 125 (by decide) (by decide)

theorem exact166 (h : r 7 150 ≤ 111) (hsmall : r 7 16 ≤ 14) :
    r 7 166 = 125 :=
  exact_from_split 166 150 16 111 14 rfl h hsmall lower166

theorem lower167 : 126 ≤ r 7 167 :=
  numeric_lower 167 371198224489864668103141492146999198967588953505662 126 (by decide) (by decide)

theorem exact167 (h : r 7 150 ≤ 111) (hsmall : r 7 17 ≤ 15) :
    r 7 167 = 126 :=
  exact_from_split 167 150 17 111 15 rfl h hsmall lower167

theorem lower171 : 129 ≤ r 7 171 :=
  numeric_lower 171 5609220092683820726945147932602157541414451187531646 129 (by decide) (by decide)

theorem exact171 (h : r 7 150 ≤ 111) (hsmall : r 7 21 ≤ 18) :
    r 7 171 = 129 :=
  exact_from_split 171 150 21 111 18 rfl h hsmall lower171

theorem lower172 : 130 ≤ r 7 172 :=
  numeric_lower 172 11595530799191199079907441007408052789925150883561342 130 (by decide) (by decide)

theorem exact172 (h : r 7 150 ≤ 111) (hsmall : r 7 22 ≤ 19) :
    r 7 172 = 130 :=
  exact_from_split 172 150 22 111 19 rfl h hsmall lower172

theorem lower173 : 131 ≤ r 7 173 :=
  numeric_lower 173 23568152212205955785832027157019843286946550275620734 131 (by decide) (by decide)

theorem exact173 (h : r 7 150 ≤ 111) (hsmall : r 7 23 ≤ 20) :
    r 7 173 = 131 :=
  exact_from_split 173 150 23 111 20 rfl h hsmall lower173

theorem lower258 : 192 ≤ r 7 258 :=
  numeric_lower 258 918987068342772275967663639062192587158883836373118223841693038609771775639422 192 (by decide) (by decide)

theorem exact258 (h : r 7 150 ≤ 111) (hsmall : r 7 108 ≤ 81) :
    r 7 258 = 192 :=
  exact_from_split 258 150 108 111 81 rfl h hsmall lower258

theorem lower262 : 195 ≤ r 7 262 :=
  numeric_lower 262 13887701062922186163407613960035238266725122118924861396260942447496042295312254 195 (by decide) (by decide)

theorem exact262 (h : r 7 150 ≤ 111) (hsmall : r 7 112 ≤ 84) :
    r 7 262 = 195 :=
  exact_from_split 262 150 112 111 84 rfl h hsmall lower262

theorem lower263 : 196 ≤ r 7 263 :=
  numeric_lower 263 28709088485298659177624700041147290471943680156126853593311513200508922889224062 196 (by decide) (by decide)

theorem exact263 (h : r 7 150 ≤ 111) (hsmall : r 7 113 ≤ 85) :
    r 7 263 = 196 :=
  exact_from_split 263 150 113 111 85 rfl h hsmall lower263

theorem lower264 : 197 ≤ r 7 264 :=
  numeric_lower 264 58351863330051605206058872203371394882380796230530837987412654706534684077047678 197 (by decide) (by decide)

theorem exact264 (h : r 7 150 ≤ 111) (hsmall : r 7 114 ≤ 86) :
    r 7 264 = 197 :=
  exact_from_split 264 150 114 111 86 rfl h hsmall lower264

theorem lower265 : 198 ≤ r 7 265 :=
  numeric_lower 265 117637413019557497262927216527819603703255028379338806775614937718586206452694910 198 (by decide) (by decide)

theorem exact265 (h : r 7 150 ≤ 111) (hsmall : r 7 115 ≤ 87) :
    r 7 265 = 198 :=
  exact_from_split 265 150 115 111 87 rfl h hsmall lower265

theorem lower269 : 201 ≤ r 7 269 :=
  numeric_lower 269 1777632804325722474855240857612369450687733528545961932845278862056028832970817406 201 (by decide) (by decide)

theorem exact269 (h : r 7 150 ≤ 111) (hsmall : r 7 119 ≤ 90) :
    r 7 269 = 201 :=
  exact_from_split 269 150 119 111 90 rfl h hsmall lower269

theorem lower270 : 202 ≤ r 7 270 :=
  numeric_lower 270 3674770394389911020675027875994712132955708957307816934067751918441677548991528830 202 (by decide) (by decide)

theorem exact270 (h : r 7 150 ≤ 111) (hsmall : r 7 120 ≤ 91) :
    r 7 270 = 202 :=
  exact_from_split 270 150 120 111 91 rfl h hsmall lower270

theorem lower271 : 203 ≤ r 7 271 :=
  numeric_lower 271 7469045574518288112314601912759397497491659814831526936512698031212974981032951678 203 (by decide) (by decide)

theorem exact271 (h : r 7 150 ≤ 111) (hsmall : r 7 121 ≤ 92) :
    r 7 271 = 203 :=
  exact_from_split 271 150 121 111 92 rfl h hsmall lower271

theorem lower272 : 204 ≤ r 7 272 :=
  numeric_lower 272 15057595934775042295593749986288768226563561529878946941402590256755569845115797374 204 (by decide) (by decide)

theorem exact272 (h : r 7 150 ≤ 111) (hsmall : r 7 122 ≤ 93) :
    r 7 272 = 204 :=
  exact_from_split 272 150 122 111 93 rfl h hsmall lower272

theorem lower276 : 207 ≤ r 7 276 :=
  numeric_lower 276 227537006021964159427409896045111148640576809551206707078319572571948226039435476862 207 (by decide) (by decide)

theorem exact276 (h : r 7 150 ≤ 111) (hsmall : r 7 126 ≤ 96) :
    r 7 276 = 207 :=
  exact_from_split 276 150 126 111 96 rfl h hsmall lower276

theorem lower277 : 208 ≤ r 7 277 :=
  numeric_lower 277 470370617550180293292342634398051011970877664432724147234796123789311261690086539134 208 (by decide) (by decide)

theorem exact277 (h : r 7 150 ≤ 111) (hsmall : r 7 127 ≤ 97) :
    r 7 277 = 208 :=
  exact_from_split 277 150 127 111 97 rfl h hsmall lower277

theorem lower278 : 209 ≤ r 7 278 :=
  numeric_lower 278 956037840606612561022208111103930738631479374195759027547749226224037332991388663678 209 (by decide) (by decide)

theorem exact278 (h : r 7 150 ≤ 111) (hsmall : r 7 128 ≤ 98) :
    r 7 278 = 209 :=
  exact_from_split 278 150 128 111 98 rfl h hsmall lower278

theorem lower279 : 210 ≤ r 7 279 :=
  numeric_lower 279 1927372286719477096481939064515690191952682793721828788173655431093489475593992912766 210 (by decide) (by decide)

theorem exact279 (h : r 7 150 ≤ 111) (hsmall : r 7 129 ≤ 99) :
    r 7 279 = 210 :=
  exact_from_split 279 150 129 111 99 rfl h hsmall lower279

theorem lower283 : 213 ≤ r 7 283 :=
  numeric_lower 283 29124736777879684089354405760044954884946378540451782085699029167438149468466911887230 213 (by decide) (by decide)

theorem exact283 (h : r 7 150 ≤ 111) (hsmall : r 7 133 ≤ 102) :
    r 7 283 = 213 :=
  exact_from_split 283 150 133 111 102 rfl h hsmall lower283

theorem lower284 : 214 ≤ r 7 284 :=
  numeric_lower 284 60207439053491349224065796269221257391224887965286014425728027723260618031750247858046 214 (by decide) (by decide)

theorem exact284 (h : r 7 150 ≤ 111) (hsmall : r 7 134 ≤ 103) :
    r 7 284 = 214 :=
  exact_from_split 284 150 134 111 103 rfl h hsmall lower284

theorem lower285 : 215 ≤ r 7 285 :=
  numeric_lower 285 122372843604714679493488577287573862403781906814954479105786024834905555158316919799678 215 (by decide) (by decide)

theorem exact285 (h : r 7 150 ≤ 111) (hsmall : r 7 135 ≤ 104) :
    r 7 285 = 215 :=
  exact_from_split 285 150 135 111 104 rfl h hsmall lower285

end Erdos142Seven.Frontier150

#print axioms Erdos142Seven.Frontier150.lower150
#print axioms Erdos142Seven.Frontier150.exact151
#print axioms Erdos142Seven.Frontier150.exact152
#print axioms Erdos142Seven.Frontier150.exact153
#print axioms Erdos142Seven.Frontier150.exact157
#print axioms Erdos142Seven.Frontier150.exact158
#print axioms Erdos142Seven.Frontier150.exact159
#print axioms Erdos142Seven.Frontier150.exact160
#print axioms Erdos142Seven.Frontier150.exact164
#print axioms Erdos142Seven.Frontier150.exact165
#print axioms Erdos142Seven.Frontier150.exact166
#print axioms Erdos142Seven.Frontier150.exact167
#print axioms Erdos142Seven.Frontier150.exact171
#print axioms Erdos142Seven.Frontier150.exact172
#print axioms Erdos142Seven.Frontier150.exact173
#print axioms Erdos142Seven.Frontier150.exact258
#print axioms Erdos142Seven.Frontier150.exact262
#print axioms Erdos142Seven.Frontier150.exact263
#print axioms Erdos142Seven.Frontier150.exact264
#print axioms Erdos142Seven.Frontier150.exact265
#print axioms Erdos142Seven.Frontier150.exact269
#print axioms Erdos142Seven.Frontier150.exact270
#print axioms Erdos142Seven.Frontier150.exact271
#print axioms Erdos142Seven.Frontier150.exact272
#print axioms Erdos142Seven.Frontier150.exact276
#print axioms Erdos142Seven.Frontier150.exact277
#print axioms Erdos142Seven.Frontier150.exact278
#print axioms Erdos142Seven.Frontier150.exact279
#print axioms Erdos142Seven.Frontier150.exact283
#print axioms Erdos142Seven.Frontier150.exact284
#print axioms Erdos142Seven.Frontier150.exact285
