import FourSeeds

/-! Six choices of repeated chord on each quartet. -/
namespace SevenDirections.Certified

variable {G : Type*} [AddCommGroup G]

abbrev W0 (m : Model G) := paired m.e 0 1 2 3
abbrev W1 (m : Model G) := paired m.e 0 2 1 3
abbrev W2 (m : Model G) := paired m.e 0 3 1 2
abbrev W3 (m : Model G) := paired m.e 1 2 0 3
abbrev W4 (m : Model G) := paired m.e 1 3 0 2
abbrev W5 (m : Model G) := paired m.e 2 3 0 1
abbrev W6 (m : Model G) := paired m.e 0 1 2 4
abbrev W7 (m : Model G) := paired m.e 0 2 1 4
abbrev W8 (m : Model G) := paired m.e 0 4 1 2
abbrev W9 (m : Model G) := paired m.e 1 2 0 4
abbrev W10 (m : Model G) := paired m.e 1 4 0 2
abbrev W11 (m : Model G) := paired m.e 2 4 0 1
abbrev W12 (m : Model G) := paired m.e 0 1 2 5
abbrev W13 (m : Model G) := paired m.e 0 2 1 5
abbrev W14 (m : Model G) := paired m.e 0 5 1 2
abbrev W15 (m : Model G) := paired m.e 1 2 0 5
abbrev W16 (m : Model G) := paired m.e 1 5 0 2
abbrev W17 (m : Model G) := paired m.e 2 5 0 1
abbrev W18 (m : Model G) := paired m.e 0 1 2 6
abbrev W19 (m : Model G) := paired m.e 0 2 1 6
abbrev W20 (m : Model G) := paired m.e 0 6 1 2
abbrev W21 (m : Model G) := paired m.e 1 2 0 6
abbrev W22 (m : Model G) := paired m.e 1 6 0 2
abbrev W23 (m : Model G) := paired m.e 2 6 0 1
abbrev W24 (m : Model G) := paired m.e 0 1 3 4
abbrev W25 (m : Model G) := paired m.e 0 3 1 4
abbrev W26 (m : Model G) := paired m.e 0 4 1 3
abbrev W27 (m : Model G) := paired m.e 1 3 0 4
abbrev W28 (m : Model G) := paired m.e 1 4 0 3
abbrev W29 (m : Model G) := paired m.e 3 4 0 1
abbrev W30 (m : Model G) := paired m.e 0 1 3 5
abbrev W31 (m : Model G) := paired m.e 0 3 1 5
abbrev W32 (m : Model G) := paired m.e 0 5 1 3
abbrev W33 (m : Model G) := paired m.e 1 3 0 5
abbrev W34 (m : Model G) := paired m.e 1 5 0 3
abbrev W35 (m : Model G) := paired m.e 3 5 0 1
abbrev W36 (m : Model G) := paired m.e 0 1 3 6
abbrev W37 (m : Model G) := paired m.e 0 3 1 6
abbrev W38 (m : Model G) := paired m.e 0 6 1 3
abbrev W39 (m : Model G) := paired m.e 1 3 0 6
abbrev W40 (m : Model G) := paired m.e 1 6 0 3
abbrev W41 (m : Model G) := paired m.e 3 6 0 1
abbrev W42 (m : Model G) := paired m.e 0 1 4 5
abbrev W43 (m : Model G) := paired m.e 0 4 1 5
abbrev W44 (m : Model G) := paired m.e 0 5 1 4
abbrev W45 (m : Model G) := paired m.e 1 4 0 5
abbrev W46 (m : Model G) := paired m.e 1 5 0 4
abbrev W47 (m : Model G) := paired m.e 4 5 0 1
abbrev W48 (m : Model G) := paired m.e 0 1 4 6
abbrev W49 (m : Model G) := paired m.e 0 4 1 6
abbrev W50 (m : Model G) := paired m.e 0 6 1 4
abbrev W51 (m : Model G) := paired m.e 1 4 0 6
abbrev W52 (m : Model G) := paired m.e 1 6 0 4
abbrev W53 (m : Model G) := paired m.e 4 6 0 1
abbrev W54 (m : Model G) := paired m.e 0 1 5 6
abbrev W55 (m : Model G) := paired m.e 0 5 1 6
abbrev W56 (m : Model G) := paired m.e 0 6 1 5
abbrev W57 (m : Model G) := paired m.e 1 5 0 6
abbrev W58 (m : Model G) := paired m.e 1 6 0 5
abbrev W59 (m : Model G) := paired m.e 5 6 0 1
abbrev W60 (m : Model G) := paired m.e 0 2 3 4
abbrev W61 (m : Model G) := paired m.e 0 3 2 4
abbrev W62 (m : Model G) := paired m.e 0 4 2 3
abbrev W63 (m : Model G) := paired m.e 2 3 0 4
abbrev W64 (m : Model G) := paired m.e 2 4 0 3
abbrev W65 (m : Model G) := paired m.e 3 4 0 2
abbrev W66 (m : Model G) := paired m.e 0 2 3 5
abbrev W67 (m : Model G) := paired m.e 0 3 2 5
abbrev W68 (m : Model G) := paired m.e 0 5 2 3
abbrev W69 (m : Model G) := paired m.e 2 3 0 5
abbrev W70 (m : Model G) := paired m.e 2 5 0 3
abbrev W71 (m : Model G) := paired m.e 3 5 0 2
abbrev W72 (m : Model G) := paired m.e 0 2 3 6
abbrev W73 (m : Model G) := paired m.e 0 3 2 6
abbrev W74 (m : Model G) := paired m.e 0 6 2 3
abbrev W75 (m : Model G) := paired m.e 2 3 0 6
abbrev W76 (m : Model G) := paired m.e 2 6 0 3
abbrev W77 (m : Model G) := paired m.e 3 6 0 2
abbrev W78 (m : Model G) := paired m.e 0 2 4 5
abbrev W79 (m : Model G) := paired m.e 0 4 2 5
abbrev W80 (m : Model G) := paired m.e 0 5 2 4
abbrev W81 (m : Model G) := paired m.e 2 4 0 5
abbrev W82 (m : Model G) := paired m.e 2 5 0 4
abbrev W83 (m : Model G) := paired m.e 4 5 0 2
abbrev W84 (m : Model G) := paired m.e 0 2 4 6
abbrev W85 (m : Model G) := paired m.e 0 4 2 6
abbrev W86 (m : Model G) := paired m.e 0 6 2 4
abbrev W87 (m : Model G) := paired m.e 2 4 0 6
abbrev W88 (m : Model G) := paired m.e 2 6 0 4
abbrev W89 (m : Model G) := paired m.e 4 6 0 2
abbrev W90 (m : Model G) := paired m.e 0 2 5 6
abbrev W91 (m : Model G) := paired m.e 0 5 2 6
abbrev W92 (m : Model G) := paired m.e 0 6 2 5
abbrev W93 (m : Model G) := paired m.e 2 5 0 6
abbrev W94 (m : Model G) := paired m.e 2 6 0 5
abbrev W95 (m : Model G) := paired m.e 5 6 0 2
abbrev W96 (m : Model G) := paired m.e 0 3 4 5
abbrev W97 (m : Model G) := paired m.e 0 4 3 5
abbrev W98 (m : Model G) := paired m.e 0 5 3 4
abbrev W99 (m : Model G) := paired m.e 3 4 0 5
abbrev W100 (m : Model G) := paired m.e 3 5 0 4
abbrev W101 (m : Model G) := paired m.e 4 5 0 3
abbrev W102 (m : Model G) := paired m.e 0 3 4 6
abbrev W103 (m : Model G) := paired m.e 0 4 3 6
abbrev W104 (m : Model G) := paired m.e 0 6 3 4
abbrev W105 (m : Model G) := paired m.e 3 4 0 6
abbrev W106 (m : Model G) := paired m.e 3 6 0 4
abbrev W107 (m : Model G) := paired m.e 4 6 0 3
abbrev W108 (m : Model G) := paired m.e 0 3 5 6
abbrev W109 (m : Model G) := paired m.e 0 5 3 6
abbrev W110 (m : Model G) := paired m.e 0 6 3 5
abbrev W111 (m : Model G) := paired m.e 3 5 0 6
abbrev W112 (m : Model G) := paired m.e 3 6 0 5
abbrev W113 (m : Model G) := paired m.e 5 6 0 3
abbrev W114 (m : Model G) := paired m.e 0 4 5 6
abbrev W115 (m : Model G) := paired m.e 0 5 4 6
abbrev W116 (m : Model G) := paired m.e 0 6 4 5
abbrev W117 (m : Model G) := paired m.e 4 5 0 6
abbrev W118 (m : Model G) := paired m.e 4 6 0 5
abbrev W119 (m : Model G) := paired m.e 5 6 0 4
abbrev W120 (m : Model G) := paired m.e 1 2 3 4
abbrev W121 (m : Model G) := paired m.e 1 3 2 4
abbrev W122 (m : Model G) := paired m.e 1 4 2 3
abbrev W123 (m : Model G) := paired m.e 2 3 1 4
abbrev W124 (m : Model G) := paired m.e 2 4 1 3
abbrev W125 (m : Model G) := paired m.e 3 4 1 2
abbrev W126 (m : Model G) := paired m.e 1 2 3 5
abbrev W127 (m : Model G) := paired m.e 1 3 2 5
abbrev W128 (m : Model G) := paired m.e 1 5 2 3
abbrev W129 (m : Model G) := paired m.e 2 3 1 5
abbrev W130 (m : Model G) := paired m.e 2 5 1 3
abbrev W131 (m : Model G) := paired m.e 3 5 1 2
abbrev W132 (m : Model G) := paired m.e 1 2 3 6
abbrev W133 (m : Model G) := paired m.e 1 3 2 6
abbrev W134 (m : Model G) := paired m.e 1 6 2 3
abbrev W135 (m : Model G) := paired m.e 2 3 1 6
abbrev W136 (m : Model G) := paired m.e 2 6 1 3
abbrev W137 (m : Model G) := paired m.e 3 6 1 2
abbrev W138 (m : Model G) := paired m.e 1 2 4 5
abbrev W139 (m : Model G) := paired m.e 1 4 2 5
abbrev W140 (m : Model G) := paired m.e 1 5 2 4
abbrev W141 (m : Model G) := paired m.e 2 4 1 5
abbrev W142 (m : Model G) := paired m.e 2 5 1 4
abbrev W143 (m : Model G) := paired m.e 4 5 1 2
abbrev W144 (m : Model G) := paired m.e 1 2 4 6
abbrev W145 (m : Model G) := paired m.e 1 4 2 6
abbrev W146 (m : Model G) := paired m.e 1 6 2 4
abbrev W147 (m : Model G) := paired m.e 2 4 1 6
abbrev W148 (m : Model G) := paired m.e 2 6 1 4
abbrev W149 (m : Model G) := paired m.e 4 6 1 2
abbrev W150 (m : Model G) := paired m.e 1 2 5 6
abbrev W151 (m : Model G) := paired m.e 1 5 2 6
abbrev W152 (m : Model G) := paired m.e 1 6 2 5
abbrev W153 (m : Model G) := paired m.e 2 5 1 6
abbrev W154 (m : Model G) := paired m.e 2 6 1 5
abbrev W155 (m : Model G) := paired m.e 5 6 1 2
abbrev W156 (m : Model G) := paired m.e 1 3 4 5
abbrev W157 (m : Model G) := paired m.e 1 4 3 5
abbrev W158 (m : Model G) := paired m.e 1 5 3 4
abbrev W159 (m : Model G) := paired m.e 3 4 1 5
abbrev W160 (m : Model G) := paired m.e 3 5 1 4
abbrev W161 (m : Model G) := paired m.e 4 5 1 3
abbrev W162 (m : Model G) := paired m.e 1 3 4 6
abbrev W163 (m : Model G) := paired m.e 1 4 3 6
abbrev W164 (m : Model G) := paired m.e 1 6 3 4
abbrev W165 (m : Model G) := paired m.e 3 4 1 6
abbrev W166 (m : Model G) := paired m.e 3 6 1 4
abbrev W167 (m : Model G) := paired m.e 4 6 1 3
abbrev W168 (m : Model G) := paired m.e 1 3 5 6
abbrev W169 (m : Model G) := paired m.e 1 5 3 6
abbrev W170 (m : Model G) := paired m.e 1 6 3 5
abbrev W171 (m : Model G) := paired m.e 3 5 1 6
abbrev W172 (m : Model G) := paired m.e 3 6 1 5
abbrev W173 (m : Model G) := paired m.e 5 6 1 3
abbrev W174 (m : Model G) := paired m.e 1 4 5 6
abbrev W175 (m : Model G) := paired m.e 1 5 4 6
abbrev W176 (m : Model G) := paired m.e 1 6 4 5
abbrev W177 (m : Model G) := paired m.e 4 5 1 6
abbrev W178 (m : Model G) := paired m.e 4 6 1 5
abbrev W179 (m : Model G) := paired m.e 5 6 1 4
abbrev W180 (m : Model G) := paired m.e 2 3 4 5
abbrev W181 (m : Model G) := paired m.e 2 4 3 5
abbrev W182 (m : Model G) := paired m.e 2 5 3 4
abbrev W183 (m : Model G) := paired m.e 3 4 2 5
abbrev W184 (m : Model G) := paired m.e 3 5 2 4
abbrev W185 (m : Model G) := paired m.e 4 5 2 3
abbrev W186 (m : Model G) := paired m.e 2 3 4 6
abbrev W187 (m : Model G) := paired m.e 2 4 3 6
abbrev W188 (m : Model G) := paired m.e 2 6 3 4
abbrev W189 (m : Model G) := paired m.e 3 4 2 6
abbrev W190 (m : Model G) := paired m.e 3 6 2 4
abbrev W191 (m : Model G) := paired m.e 4 6 2 3
abbrev W192 (m : Model G) := paired m.e 2 3 5 6
abbrev W193 (m : Model G) := paired m.e 2 5 3 6
abbrev W194 (m : Model G) := paired m.e 2 6 3 5
abbrev W195 (m : Model G) := paired m.e 3 5 2 6
abbrev W196 (m : Model G) := paired m.e 3 6 2 5
abbrev W197 (m : Model G) := paired m.e 5 6 2 3
abbrev W198 (m : Model G) := paired m.e 2 4 5 6
abbrev W199 (m : Model G) := paired m.e 2 5 4 6
abbrev W200 (m : Model G) := paired m.e 2 6 4 5
abbrev W201 (m : Model G) := paired m.e 4 5 2 6
abbrev W202 (m : Model G) := paired m.e 4 6 2 5
abbrev W203 (m : Model G) := paired m.e 5 6 2 4
abbrev W204 (m : Model G) := paired m.e 3 4 5 6
abbrev W205 (m : Model G) := paired m.e 3 5 4 6
abbrev W206 (m : Model G) := paired m.e 3 6 4 5
abbrev W207 (m : Model G) := paired m.e 4 5 3 6
abbrev W208 (m : Model G) := paired m.e 4 6 3 5
abbrev W209 (m : Model G) := paired m.e 5 6 3 4

theorem branch0 (m : Model G)
    (f0 : W0 m → False)
    (f1 : W1 m → False)
    (f2 : W2 m → False)
    (f3 : W3 m → False)
    (f4 : W4 m → False)
    (f5 : W5 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=2) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch1 (m : Model G)
    (f0 : W6 m → False)
    (f1 : W7 m → False)
    (f2 : W8 m → False)
    (f3 : W9 m → False)
    (f4 : W10 m → False)
    (f5 : W11 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=2) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch2 (m : Model G)
    (f0 : W12 m → False)
    (f1 : W13 m → False)
    (f2 : W14 m → False)
    (f3 : W15 m → False)
    (f4 : W16 m → False)
    (f5 : W17 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=2) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch3 (m : Model G)
    (f0 : W18 m → False)
    (f1 : W19 m → False)
    (f2 : W20 m → False)
    (f3 : W21 m → False)
    (f4 : W22 m → False)
    (f5 : W23 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=2) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch4 (m : Model G)
    (f0 : W24 m → False)
    (f1 : W25 m → False)
    (f2 : W26 m → False)
    (f3 : W27 m → False)
    (f4 : W28 m → False)
    (f5 : W29 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch5 (m : Model G)
    (f0 : W30 m → False)
    (f1 : W31 m → False)
    (f2 : W32 m → False)
    (f3 : W33 m → False)
    (f4 : W34 m → False)
    (f5 : W35 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=3) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch6 (m : Model G)
    (f0 : W36 m → False)
    (f1 : W37 m → False)
    (f2 : W38 m → False)
    (f3 : W39 m → False)
    (f4 : W40 m → False)
    (f5 : W41 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=3) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch7 (m : Model G)
    (f0 : W42 m → False)
    (f1 : W43 m → False)
    (f2 : W44 m → False)
    (f3 : W45 m → False)
    (f4 : W46 m → False)
    (f5 : W47 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=4) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch8 (m : Model G)
    (f0 : W48 m → False)
    (f1 : W49 m → False)
    (f2 : W50 m → False)
    (f3 : W51 m → False)
    (f4 : W52 m → False)
    (f5 : W53 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=4) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch9 (m : Model G)
    (f0 : W54 m → False)
    (f1 : W55 m → False)
    (f2 : W56 m → False)
    (f3 : W57 m → False)
    (f4 : W58 m → False)
    (f5 : W59 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=1) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch10 (m : Model G)
    (f0 : W60 m → False)
    (f1 : W61 m → False)
    (f2 : W62 m → False)
    (f3 : W63 m → False)
    (f4 : W64 m → False)
    (f5 : W65 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=2) (c:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch11 (m : Model G)
    (f0 : W66 m → False)
    (f1 : W67 m → False)
    (f2 : W68 m → False)
    (f3 : W69 m → False)
    (f4 : W70 m → False)
    (f5 : W71 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=2) (c:=3) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch12 (m : Model G)
    (f0 : W72 m → False)
    (f1 : W73 m → False)
    (f2 : W74 m → False)
    (f3 : W75 m → False)
    (f4 : W76 m → False)
    (f5 : W77 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=2) (c:=3) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch13 (m : Model G)
    (f0 : W78 m → False)
    (f1 : W79 m → False)
    (f2 : W80 m → False)
    (f3 : W81 m → False)
    (f4 : W82 m → False)
    (f5 : W83 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=2) (c:=4) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch14 (m : Model G)
    (f0 : W84 m → False)
    (f1 : W85 m → False)
    (f2 : W86 m → False)
    (f3 : W87 m → False)
    (f4 : W88 m → False)
    (f5 : W89 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=2) (c:=4) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch15 (m : Model G)
    (f0 : W90 m → False)
    (f1 : W91 m → False)
    (f2 : W92 m → False)
    (f3 : W93 m → False)
    (f4 : W94 m → False)
    (f5 : W95 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=2) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch16 (m : Model G)
    (f0 : W96 m → False)
    (f1 : W97 m → False)
    (f2 : W98 m → False)
    (f3 : W99 m → False)
    (f4 : W100 m → False)
    (f5 : W101 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch17 (m : Model G)
    (f0 : W102 m → False)
    (f1 : W103 m → False)
    (f2 : W104 m → False)
    (f3 : W105 m → False)
    (f4 : W106 m → False)
    (f5 : W107 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=3) (c:=4) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch18 (m : Model G)
    (f0 : W108 m → False)
    (f1 : W109 m → False)
    (f2 : W110 m → False)
    (f3 : W111 m → False)
    (f4 : W112 m → False)
    (f5 : W113 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=3) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch19 (m : Model G)
    (f0 : W114 m → False)
    (f1 : W115 m → False)
    (f2 : W116 m → False)
    (f3 : W117 m → False)
    (f4 : W118 m → False)
    (f5 : W119 m → False)
    : False := by
  rcases m.choices (a:=0) (b:=4) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch20 (m : Model G)
    (f0 : W120 m → False)
    (f1 : W121 m → False)
    (f2 : W122 m → False)
    (f3 : W123 m → False)
    (f4 : W124 m → False)
    (f5 : W125 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=2) (c:=3) (d:=4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch21 (m : Model G)
    (f0 : W126 m → False)
    (f1 : W127 m → False)
    (f2 : W128 m → False)
    (f3 : W129 m → False)
    (f4 : W130 m → False)
    (f5 : W131 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=2) (c:=3) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch22 (m : Model G)
    (f0 : W132 m → False)
    (f1 : W133 m → False)
    (f2 : W134 m → False)
    (f3 : W135 m → False)
    (f4 : W136 m → False)
    (f5 : W137 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=2) (c:=3) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch23 (m : Model G)
    (f0 : W138 m → False)
    (f1 : W139 m → False)
    (f2 : W140 m → False)
    (f3 : W141 m → False)
    (f4 : W142 m → False)
    (f5 : W143 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=2) (c:=4) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch24 (m : Model G)
    (f0 : W144 m → False)
    (f1 : W145 m → False)
    (f2 : W146 m → False)
    (f3 : W147 m → False)
    (f4 : W148 m → False)
    (f5 : W149 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=2) (c:=4) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch25 (m : Model G)
    (f0 : W150 m → False)
    (f1 : W151 m → False)
    (f2 : W152 m → False)
    (f3 : W153 m → False)
    (f4 : W154 m → False)
    (f5 : W155 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=2) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch26 (m : Model G)
    (f0 : W156 m → False)
    (f1 : W157 m → False)
    (f2 : W158 m → False)
    (f3 : W159 m → False)
    (f4 : W160 m → False)
    (f5 : W161 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch27 (m : Model G)
    (f0 : W162 m → False)
    (f1 : W163 m → False)
    (f2 : W164 m → False)
    (f3 : W165 m → False)
    (f4 : W166 m → False)
    (f5 : W167 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=3) (c:=4) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch28 (m : Model G)
    (f0 : W168 m → False)
    (f1 : W169 m → False)
    (f2 : W170 m → False)
    (f3 : W171 m → False)
    (f4 : W172 m → False)
    (f5 : W173 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=3) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch29 (m : Model G)
    (f0 : W174 m → False)
    (f1 : W175 m → False)
    (f2 : W176 m → False)
    (f3 : W177 m → False)
    (f4 : W178 m → False)
    (f5 : W179 m → False)
    : False := by
  rcases m.choices (a:=1) (b:=4) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch30 (m : Model G)
    (f0 : W180 m → False)
    (f1 : W181 m → False)
    (f2 : W182 m → False)
    (f3 : W183 m → False)
    (f4 : W184 m → False)
    (f5 : W185 m → False)
    : False := by
  rcases m.choices (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch31 (m : Model G)
    (f0 : W186 m → False)
    (f1 : W187 m → False)
    (f2 : W188 m → False)
    (f3 : W189 m → False)
    (f4 : W190 m → False)
    (f5 : W191 m → False)
    : False := by
  rcases m.choices (a:=2) (b:=3) (c:=4) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch32 (m : Model G)
    (f0 : W192 m → False)
    (f1 : W193 m → False)
    (f2 : W194 m → False)
    (f3 : W195 m → False)
    (f4 : W196 m → False)
    (f5 : W197 m → False)
    : False := by
  rcases m.choices (a:=2) (b:=3) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch33 (m : Model G)
    (f0 : W198 m → False)
    (f1 : W199 m → False)
    (f2 : W200 m → False)
    (f3 : W201 m → False)
    (f4 : W202 m → False)
    (f5 : W203 m → False)
    : False := by
  rcases m.choices (a:=2) (b:=4) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

theorem branch34 (m : Model G)
    (f0 : W204 m → False)
    (f1 : W205 m → False)
    (f2 : W206 m → False)
    (f3 : W207 m → False)
    (f4 : W208 m → False)
    (f5 : W209 m → False)
    : False := by
  rcases m.choices (a:=3) (b:=4) (c:=5) (d:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with h|h|h|h|h|h
  · exact f0 h
  · exact f1 h
  · exact f2 h
  · exact f3 h
  · exact f4 h
  · exact f5 h

end SevenDirections.Certified
