import SubCheck

namespace Rank142.Seven

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem profile0 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 37797892 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 14 (.miss 1090929049) (.split 15 (.miss 68322475) (.split 25 (.miss 2516588256) (.split 2 (.miss 545595733) (.split 22 (.miss 19088736256) (.hit 37797892)))))) 0 37797892 h (by decide +kernel) (by simp) hu hc
private theorem profile1 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 42993792 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 272830669) (.split 23 (.miss 545595733) (.split 11 (.miss 136612147) (.split 20 (.miss 2153256462) (.split 25 (.miss 34177639) (.hit 42993792)))))) 0 42993792 h (by decide +kernel) (by simp) hu hc
private theorem profile2 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 269008962 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 14 (.miss 1090929049) (.split 28 (.miss 19088736256) (.split 6 (.miss 545595733) (.split 15 (.miss 9885351936) (.split 19 (.miss 32245284864) (.hit 269008960)))))) 0 269008962 h (by decide +kernel) (by simp) hu hc
private theorem profile3 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 277874689 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 4999621472) (.split 28 (.miss 2516588256) (.split 0 (.miss 34177639) (.split 20 (.miss 2153256462) (.split 23 (.miss 17209258012) (.hit 277874689)))))) 0 277874689 h (by decide +kernel) (by simp) hu hc
private theorem profile4 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 277874721 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 23 (.miss 17209258012) (.split 28 (.miss 19058946496) (.split 20 (.miss 2153256462) (.split 11 (.miss 32212286976) (.split 0 (.miss 1090929049) (.hit 277874689)))))) 0 277874721 h (by decide +kernel) (by simp) hu hc
private theorem profile5 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 277874753 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 9865022880) (.split 20 (.miss 2153256462) (.split 23 (.miss 17209258012) (.split 28 (.miss 34326183936) (.split 0 (.miss 1090929049) (.hit 277874689)))))) 0 277874753 h (by decide +kernel) (by simp) hu hc
private theorem profile6 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 277907457 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 4999621472) (.split 28 (.miss 2516588256) (.split 23 (.miss 17209258012) (.split 0 (.miss 1090929049) (.split 20 (.miss 2153256462) (.hit 277874689)))))) 0 277907457 h (by decide +kernel) (by simp) hu hc
private theorem profile7 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 303120386 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 14 (.miss 1090929049) (.split 1 (.miss 136612147) (.split 20 (.miss 9885351936) (.split 16 (.miss 545595733) (.split 25 (.miss 4999621472) (.hit 34684930)))))) 0 303120386 h (by decide +kernel) (by simp) hu hc
private theorem profile8 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 310412353 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 10 (.miss 2153256462) (.split 23 (.miss 4305988118) (.split 0 (.miss 1090929049) (.split 15 (.miss 9885351936) (.split 6 (.split 25 (.miss 4999621472) (.split 28 (.miss 19058946496) (.hit 310412289))) (.split 25 (.split 28 (.miss 34326183936) (.hit 276857921)) (.hit 41976897))))))) 0 310412353 h (by decide +kernel) (by simp) hu hc
private theorem profile9 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 318768194 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 24 (.miss 1090929049) (.split 1 (.miss 136612147) (.split 10 (.miss 9865022880) (.split 6 (.miss 545595733) (.split 25 (.miss 5010980864) (.hit 50332738)))))) 0 318768194 h (by decide +kernel) (by simp) hu hc
private theorem profile10 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 318900228 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 136612147) (.split 2 (.miss 545595733) (.split 17 (.miss 68322475) (.split 25 (.miss 5010980864) (.split 24 (.miss 32245284864) (.split 28 (.miss 19058946496) (.hit 318900228))))))) 0 318900228 h (by decide +kernel) (by simp) hu hc
private theorem profile11 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 319883272 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 136612147) (.split 16 (.miss 545595733) (.split 28 (.miss 19058946496) (.split 3 (.split 20 (.miss 68322475) (.split 24 (.miss 1090929049) (.hit 286328832))) (.split 20 (.split 24 (.miss 9885351936) (.hit 285280264)) (.hit 269551624)))))) 0 319883272 h (by decide +kernel) (by simp) hu hc
private theorem profile12 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1074275329 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 19 (.miss 2522578944) (.split 30 (.miss 9885351936) (.split 0 (.miss 136612147) (.split 10 (.miss 8609877018) (.split 13 (.miss 17209258012) (.hit 1074275329)))))) 0 1074275329 h (by decide +kernel) (by simp) hu hc
private theorem profile13 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1074275361 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 19 (.miss 2522578944) (.split 30 (.miss 9885351936) (.split 13 (.miss 17209258012) (.split 0 (.miss 272830669) (.split 10 (.miss 8609877018) (.hit 1074275329)))))) 0 1074275361 h (by decide +kernel) (by simp) hu hc
private theorem profile14 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1074275393 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 19 (.miss 2522578944) (.split 30 (.miss 9885351936) (.split 10 (.miss 8609877018) (.split 0 (.miss 136612147) (.split 13 (.miss 17209258012) (.hit 1074275329)))))) 0 1074275393 h (by decide +kernel) (by simp) hu hc
private theorem profile15 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1074303042 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 30 (.miss 1090929049) (.split 12 (.miss 17209258012) (.split 6 (.miss 545595733) (.split 1 (.miss 8609877018) (.split 19 (.miss 32245284864) (.hit 1074270274)))))) 0 1074303042 h (by decide +kernel) (by simp) hu hc
private theorem profile16 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1074307138 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 30 (.miss 1090929049) (.split 13 (.miss 17209258012) (.split 6 (.miss 272830669) (.split 1 (.miss 8609877018) (.split 19 (.miss 32245284864) (.hit 1074274370)))))) 0 1074307138 h (by decide +kernel) (by simp) hu hc
private theorem profile17 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1074308097 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 17209258012) (.split 30 (.miss 19088736256) (.split 10 (.miss 8609877018) (.split 19 (.miss 32245284864) (.split 0 (.miss 272830669) (.hit 1074275329)))))) 0 1074308097 h (by decide +kernel) (by simp) hu hc
private theorem profile18 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1108346884 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 272830669) (.split 30 (.miss 1090929049) (.split 11 (.miss 136612147) (.split 20 (.miss 68322475) (.split 25 (.miss 2516588256) (.hit 1108346884)))))) 0 1108346884 h (by decide +kernel) (by simp) hu hc
private theorem profile19 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1108353025 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 4305988118) (.split 20 (.miss 2153256462) (.split 0 (.miss 136612147) (.split 25 (.miss 2516588256) (.split 30 (.miss 9865022880) (.hit 1108353025)))))) 0 1108353025 h (by decide +kernel) (by simp) hu hc
private theorem profile20 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1108353057 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 4305988118) (.split 20 (.miss 2153256462) (.split 30 (.miss 19088736256) (.split 0 (.miss 272830669) (.split 25 (.miss 5010980864) (.hit 1108353025)))))) 0 1108353057 h (by decide +kernel) (by simp) hu hc
private theorem profile21 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1111558152 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 136612147) (.split 30 (.miss 19058946496) (.split 16 (.miss 545595733) (.split 3 (.miss 68322475) (.split 22 (.miss 32245284864) (.split 25 (.miss 2516588256) (.hit 1111558152))))))) 0 1111558152 h (by decide +kernel) (by simp) hu hc
private theorem profile22 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1149241474 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 23 (.miss 545595733) (.split 1 (.miss 34177639) (.split 11 (.miss 4999621472) (.split 7 (.miss 272830669) (.split 26 (.miss 2522578944) (.hit 75499650)))))) 0 1149241474 h (by decide +kernel) (by simp) hu hc
private theorem profile23 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1343266946 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 545595733) (.split 15 (.miss 5010980864) (.split 20 (.miss 32245284864) (.split 7 (.split 28 (.miss 272830669) (.split 30 (.miss 1090929049) (.hit 1343266816))) (.split 28 (.split 30 (.miss 19088736256) (.hit 1074831488)) (.hit 269525120)))))) 0 1343266946 h (by decide +kernel) (by simp) hu hc
private theorem profile24 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1376847876 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 136612147) (.split 20 (.miss 68322475) (.split 2 (.miss 17209258012) (.split 30 (.miss 1090929049) (.split 25 (.split 16 (.miss 5010980864) (.split 28 (.miss 2516588256) (.hit 1343293444))) (.hit 1108346884)))))) 0 1376847876 h (by decide +kernel) (by simp) hu hc
private theorem profile25 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 1376854145 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 4305988118) (.split 20 (.miss 2153256462) (.split 0 (.miss 136612147) (.split 25 (.split 16 (.miss 5010980864) (.split 7 (.split 28 (.miss 2516588256) (.split 30 (.miss 9865022880) (.hit 1343299585))) (.split 28 (.split 30 (.miss 34326183936) (.hit 1074864257)) (.hit 269557889)))) (.split 30 (.split 7 (.miss 9865022880) (.split 16 (.split 28 (.miss 19088736256) (.hit 303046785)) (.hit 34676865))) (.hit 1108353025)))))) 0 1376854145 h (by decide +kernel) (by simp) hu hc
private theorem profile26 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2155905288 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 4999621472) (.split 31 (.miss 2516588256) (.split 3 (.miss 272830669) (.split 15 (.miss 34177639) (.split 23 (.miss 4305988118) (.hit 2155905288)))))) 0 2155905288 h (by decide +kernel) (by simp) hu hc
private theorem profile27 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2155907200 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 272830669) (.split 23 (.miss 545595733) (.split 11 (.miss 8609877018) (.split 15 (.miss 34177639) (.split 31 (.miss 2153256462) (.hit 2155907200)))))) 0 2155907200 h (by decide +kernel) (by simp) hu hc
private theorem profile28 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2156003586 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 4999621472) (.split 31 (.miss 2516588256) (.split 1 (.miss 34177639) (.split 17 (.miss 272830669) (.split 23 (.miss 17209258012) (.hit 2156003586)))))) 0 2156003586 h (by decide +kernel) (by simp) hu hc
private theorem profile29 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2164301952 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 545595733) (.split 15 (.miss 34177639) (.split 7 (.miss 272830669) (.split 24 (.miss 8609877018) (.split 31 (.miss 2153256462) (.hit 2164301952)))))) 0 2164301952 h (by decide +kernel) (by simp) hu hc
private theorem profile30 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2164819010 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 6 (.miss 272830669) (.split 24 (.miss 1090929049) (.split 10 (.miss 9865022880) (.split 31 (.miss 34326183936) (.split 1 (.split 15 (.miss 136612147) (.split 19 (.miss 4305988118) (.hit 2164819008))) (.split 15 (.split 19 (.miss 5010980864) (.hit 2164786242)) (.hit 2164294722))))))) 0 2164819010 h (by decide +kernel) (by simp) hu hc
private theorem profile31 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2164826244 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 24 (.miss 8609877018) (.split 7 (.miss 9865022880) (.split 13 (.miss 4999621472) (.split 15 (.miss 136612147) (.split 31 (.miss 34326183936) (.hit 2164301952)))))) 0 2164826244 h (by decide +kernel) (by simp) hu hc
private theorem profile32 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2189558018 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 9865022880) (.split 17 (.miss 272830669) (.split 31 (.miss 32212286976) (.split 1 (.miss 8609877018) (.split 23 (.miss 17209258012) (.hit 2156003586)))))) 0 2189558018 h (by decide +kernel) (by simp) hu hc
private theorem profile33 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2198904962 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 272830669) (.split 13 (.miss 545595733) (.split 24 (.miss 19088736256) (.split 15 (.split 25 (.miss 5010980864) (.split 1 (.miss 136612147) (.hit 50339970))) (.split 31 (.split 25 (.miss 34326183936) (.split 1 (.split 20 (.miss 2153256462) (.hit 51421312)) (.hit 50339970))) (.hit 2164301952)))))) 0 2198904962 h (by decide +kernel) (by simp) hu hc
private theorem profile34 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2223112450 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 4999621472) (.split 23 (.miss 17209258012) (.split 1 (.miss 34177639) (.split 31 (.miss 32212286976) (.split 17 (.miss 272830669) (.hit 2156003586)))))) 0 2223112450 h (by decide +kernel) (by simp) hu hc
private theorem profile35 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 2231410817 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 4305988118) (.split 24 (.miss 8609877018) (.split 15 (.miss 5010980864) (.split 31 (.miss 2153256462) (.split 7 (.split 0 (.miss 272830669) (.split 26 (.miss 9865022880) (.hit 2231410689))) (.hit 2164301952)))))) 0 2231410817 h (by decide +kernel) (by simp) hu hc
private theorem profile36 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3229616129 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 0 (.miss 34177639) (.split 31 (.miss 2153256462) (.split 11 (.miss 8609877018) (.split 23 (.miss 17209258012) (.split 30 (.miss 19058946496) (.hit 3229616129)))))) 0 3229616129 h (by decide +kernel) (by simp) hu hc
private theorem profile37 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3229616161 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 23 (.miss 17209258012) (.split 31 (.miss 2153256462) (.split 30 (.miss 19058946496) (.split 0 (.miss 272830669) (.split 11 (.miss 8609877018) (.hit 3229616129)))))) 0 3229616161 h (by decide +kernel) (by simp) hu hc
private theorem profile38 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3229616193 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 31 (.miss 2153256462) (.split 23 (.miss 17209258012) (.split 0 (.miss 68322475) (.split 11 (.miss 8609877018) (.split 30 (.miss 9885351936) (.hit 3229616129)))))) 0 3229616193 h (by decide +kernel) (by simp) hu hc
private theorem profile39 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3254788162 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 30 (.miss 1090929049) (.split 1 (.miss 68322475) (.split 13 (.miss 17209258012) (.split 25 (.miss 5010980864) (.split 6 (.miss 272830669) (.split 31 (.miss 32245284864) (.hit 3254788162))))))) 0 3254788162 h (by decide +kernel) (by simp) hu hc
private theorem profile40 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3254910992 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 4 (.miss 136612147) (.split 25 (.miss 34177639) (.split 31 (.miss 2153256462) (.split 17 (.miss 68322475) (.split 30 (.miss 9865022880) (.hit 3254910992)))))) 0 3254910992 h (by decide +kernel) (by simp) hu hc
private theorem profile41 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3255863300 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 272830669) (.split 30 (.miss 1090929049) (.split 11 (.split 15 (.miss 136612147) (.split 31 (.miss 32212286976) (.split 20 (.miss 8609877018) (.split 25 (.miss 4999621472) (.hit 3255861252))))) (.split 15 (.split 20 (.miss 68322475) (.split 25 (.miss 5010980864) (.hit 1108346884))) (.split 31 (.split 20 (.miss 32245284864) (.split 25 (.miss 2516588256) (.hit 1108346884))) (.hit 3221260292)))))) 0 3255863300 h (by decide +kernel) (by simp) hu hc
private theorem profile42 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3255869505 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 4305988118) (.split 30 (.miss 9865022880) (.split 20 (.miss 8609877018) (.split 0 (.split 15 (.miss 136612147) (.split 6 (.miss 272830669) (.hit 1074831424))) (.split 25 (.split 15 (.miss 5010980864) (.split 6 (.split 31 (.miss 2516588256) (.hit 3222315009)) (.hit 1074831424))) (.hit 1108353025)))))) 0 3255869505 h (by decide +kernel) (by simp) hu hc
private theorem profile43 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3263234050 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 30 (.miss 1090929049) (.split 1 (.miss 68322475) (.split 23 (.miss 17209258012) (.split 25 (.miss 4999621472) (.split 16 (.miss 272830669) (.split 31 (.miss 32212286976) (.hit 3263234050))))))) 0 3263234050 h (by decide +kernel) (by simp) hu hc
private theorem profile44 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3263236097 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 30 (.miss 19058946496) (.split 11 (.miss 8609877018) (.split 31 (.miss 2153256462) (.split 0 (.miss 68322475) (.split 23 (.miss 17209258012) (.hit 3229616129)))))) 0 3263236097 h (by decide +kernel) (by simp) hu hc
private theorem profile45 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3296755976 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 3 (.miss 272830669) (.split 23 (.miss 4305988118) (.split 8 (.miss 4999621472) (.split 31 (.miss 32212286976) (.split 15 (.miss 34177639) (.hit 2155905288)))))) 0 3296755976 h (by decide +kernel) (by simp) hu hc
private theorem profile46 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 3296757889 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 8609877018) (.split 23 (.miss 17209258012) (.split 31 (.miss 2153256462) (.split 0 (.split 7 (.miss 272830669) (.split 15 (.miss 34177639) (.hit 2155907200))) (.split 30 (.split 7 (.miss 19058946496) (.split 15 (.split 26 (.miss 9885351936) (.hit 2222983297)) (.hit 2155907200))) (.hit 3229616129)))))) 0 3296757889 h (by decide +kernel) (by simp) hu hc
private theorem profile47 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8590008450 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 16 (.miss 2522578944) (.split 33 (.miss 9885351936) (.split 1 (.miss 136612147) (.split 7 (.miss 1090929049) (.split 13 (.miss 17209258012) (.hit 8590008450)))))) 0 8590008450 h (by decide +kernel) (by simp) hu hc
private theorem profile48 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8594169984 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 545595733) (.split 15 (.miss 34177639) (.split 7 (.miss 1090929049) (.split 22 (.miss 2153256462) (.split 33 (.miss 8609877018) (.hit 8594169984)))))) 0 8594169984 h (by decide +kernel) (by simp) hu hc
private theorem profile49 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8594653249 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 33 (.miss 8609877018) (.split 0 (.miss 68322475) (.split 6 (.miss 2516588256) (.split 19 (.miss 4305988118) (.split 22 (.miss 17209258012) (.hit 8594653249)))))) 0 8594653249 h (by decide +kernel) (by simp) hu hc
private theorem profile50 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8594694272 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 1090929049) (.split 13 (.miss 545595733) (.split 33 (.miss 8609877018) (.split 15 (.miss 136612147) (.split 22 (.miss 19088736256) (.hit 8594169984)))))) 0 8594694272 h (by decide +kernel) (by simp) hu hc
private theorem profile51 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8598847553 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 33 (.miss 8609877018) (.split 0 (.miss 68322475) (.split 6 (.miss 2516588256) (.split 19 (.miss 2153256462) (.split 23 (.miss 17209258012) (.hit 8598847553)))))) 0 8598847553 h (by decide +kernel) (by simp) hu hc
private theorem profile52 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8598849668 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 68322475) (.split 33 (.miss 9885351936) (.split 11 (.miss 136612147) (.split 19 (.miss 2522578944) (.split 23 (.miss 19088736256) (.hit 8598849664)))))) 0 8598849668 h (by decide +kernel) (by simp) hu hc
private theorem profile53 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8623562882 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 33 (.miss 9885351936) (.split 1 (.miss 136612147) (.split 16 (.miss 19088736256) (.split 7 (.miss 1090929049) (.split 13 (.miss 17209258012) (.hit 8590008450)))))) 0 8623562882 h (by decide +kernel) (by simp) hu hc
private theorem profile54 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8627724416 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 545595733) (.split 22 (.miss 2153256462) (.split 15 (.miss 136612147) (.split 7 (.miss 1090929049) (.split 33 (.miss 8609877018) (.hit 8594169984)))))) 0 8627724416 h (by decide +kernel) (by simp) hu hc
private theorem profile55 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8859459585 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 13 (.miss 4305988118) (.split 28 (.miss 2516588256) (.split 15 (.miss 5010980864) (.split 20 (.miss 2153256462) (.split 0 (.miss 1090929049) (.split 33 (.miss 9865022880) (.hit 8859459585))))))) 0 8859459585 h (by decide +kernel) (by simp) hu hc
private theorem profile56 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8866758914 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 1 (.miss 34177639) (.split 28 (.miss 272830669) (.split 8 (.miss 1090929049) (.split 23 (.miss 17209258012) (.split 33 (.miss 32212286976) (.hit 8866758914)))))) 0 8866758914 h (by decide +kernel) (by simp) hu hc
private theorem profile57 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8891957380 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 545595733) (.split 33 (.miss 8609877018) (.split 7 (.miss 1090929049) (.split 15 (.miss 136612147) (.split 25 (.miss 4999621472) (.split 28 (.miss 19088736256) (.hit 8891957380))))))) 0 8891957380 h (by decide +kernel) (by simp) hu hc
private theorem profile58 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8893038608 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 4 (.miss 136612147) (.split 33 (.miss 9865022880) (.split 20 (.miss 68322475) (.split 25 (.miss 4999621472) (.split 28 (.miss 19058946496) (.hit 8892973072)))))) 0 8893038608 h (by decide +kernel) (by simp) hu hc
private theorem profile59 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 8900313346 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 1 (.miss 68322475) (.split 33 (.miss 32212286976) (.split 28 (.miss 272830669) (.split 8 (.miss 1090929049) (.split 23 (.miss 17209258012) (.hit 8866758914)))))) 0 8900313346 h (by decide +kernel) (by simp) hu hc
private theorem profile60 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 9160392964 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 272830669) (.split 33 (.miss 8609877018) (.split 8 (.miss 1090929049) (.split 15 (.miss 68322475) (.split 25 (.miss 2516588256) (.split 29 (.miss 19088736256) (.hit 9160392964))))))) 0 9160392964 h (by decide +kernel) (by simp) hu hc
private theorem profile61 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 9162522632 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 3 (.miss 68322475) (.split 33 (.miss 9865022880) (.split 21 (.miss 136612147) (.split 25 (.miss 2516588256) (.split 29 (.miss 19058946496) (.hit 9162457096)))))) 0 9162522632 h (by decide +kernel) (by simp) hu hc
private theorem profile62 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 10746921220 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 136612147) (.split 20 (.miss 68322475) (.split 31 (.miss 2516588256) (.split 2 (.split 16 (.miss 34177639) (.split 23 (.miss 4305988118) (.hit 2156986624))) (.split 16 (.split 23 (.miss 5010980864) (.hit 2156921092)) (.hit 2148598020)))))) 0 10746921220 h (by decide +kernel) (by simp) hu hc
private theorem profile63 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 10780442689 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 23 (.miss 4305988118) (.split 33 (.miss 9865022880) (.split 0 (.miss 1090929049) (.split 6 (.miss 19058946496) (.split 20 (.split 31 (.miss 2153256462) (.hit 10745806913)) (.hit 8599371841)))))) 0 10780442689 h (by decide +kernel) (by simp) hu hc
private theorem profile64 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 10780442888 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 23 (.miss 4305988118) (.split 8 (.miss 19058946496) (.split 3 (.miss 272830669) (.split 25 (.split 31 (.miss 2516588256) (.split 15 (.miss 34177639) (.hit 2155905288))) (.split 33 (.split 31 (.miss 32212286976) (.split 15 (.split 20 (.miss 9885351936) (.hit 2190475528)) (.hit 2155905288))) (.hit 8631877896)))))) 0 10780442888 h (by decide +kernel) (by simp) hu hc
private theorem profile65 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 10780444802 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 272830669) (.split 23 (.miss 545595733) (.split 11 (.split 25 (.miss 4999621472) (.split 1 (.split 15 (.miss 136612147) (.split 20 (.split 31 (.miss 2153256462) (.split 33 (.miss 8609877018) (.hit 10779394176))) (.split 31 (.split 33 (.miss 32212286976) (.hit 8632959104)) (.hit 2190508160)))) (.split 33 (.split 31 (.miss 32212286976) (.split 15 (.split 20 (.miss 9885351936) (.hit 2190475394)) (.hit 2189459586))) (.hit 8631877762)))) (.split 25 (.split 15 (.split 1 (.miss 34177639) (.split 20 (.split 31 (.miss 2522578944) (.split 33 (.miss 9885351936) (.hit 10745809026))) (.split 31 (.split 33 (.miss 34326183936) (.hit 8599373954)) (.hit 2156923010)))) (.split 31 (.split 33 (.miss 34326183936) (.split 1 (.split 20 (.miss 2153256462) (.hit 8599406720)) (.hit 8598358146))) (.hit 2155907200))) (.split 20 (.split 1 (.split 31 (.miss 2153256462) (.split 15 (.split 33 (.miss 9885351936) (.hit 10779363456)) (.hit 2155907200))) (.split 15 (.split 33 (.miss 9885351936) (.hit 8631877762)) (.hit 41977986))) (.hit 42993792)))))) 0 10780444802 h (by decide +kernel) (by simp) hu hc
private theorem profile66 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 11341398276 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 34177639) (.split 8 (.miss 136612147) (.split 29 (.miss 5010980864) (.split 26 (.miss 68322475) (.split 33 (.miss 8609877018) (.hit 9193914628)))))) 0 11341398276 h (by decide +kernel) (by simp) hu hc
private theorem profile67 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 11341463568 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 4 (.miss 136612147) (.split 16 (.miss 34177639) (.split 29 (.miss 4999621472) (.split 26 (.miss 68322475) (.split 31 (.miss 2153256462) (.hit 2751528976)))))) 0 11341463568 h (by decide +kernel) (by simp) hu hc
private theorem profile68 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 11341660164 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 34177639) (.split 18 (.miss 136612147) (.split 29 (.miss 4999621472) (.split 26 (.miss 68322475) (.split 33 (.miss 8609877018) (.hit 9194176516)))))) 0 11341660164 h (by decide +kernel) (by simp) hu hc
private theorem profile69 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 11343527944 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 29 (.miss 545595733) (.split 3 (.miss 272830669) (.split 15 (.miss 34177639) (.split 21 (.miss 4305988118) (.split 26 (.split 31 (.miss 2516588256) (.split 33 (.miss 9865022880) (.hit 11276419080))) (.split 31 (.split 33 (.miss 32212286976) (.hit 9196044296)) (.hit 2753593352))))))) 0 11343527944 h (by decide +kernel) (by simp) hu hc
private theorem profile70 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17179904132 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 15 (.miss 2522578944) (.split 34 (.miss 19088736256) (.split 2 (.miss 545595733) (.split 7 (.miss 1090929049) (.split 11 (.miss 8609877018) (.hit 17179904132)))))) 0 17179904132 h (by decide +kernel) (by simp) hu hc
private theorem profile71 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17180985472 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 136612147) (.split 16 (.miss 34177639) (.split 7 (.miss 1090929049) (.split 20 (.miss 2153256462) (.split 34 (.miss 17209258012) (.hit 17180985472)))))) 0 17180985472 h (by decide +kernel) (by simp) hu hc
private theorem profile72 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17189306401 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 20 (.miss 2153256462) (.split 5 (.miss 2516588256) (.split 34 (.miss 19058946496) (.split 0 (.miss 272830669) (.split 23 (.miss 4305988118) (.hit 17189306401)))))) 0 17189306401 h (by decide +kernel) (by simp) hu hc
private theorem profile73 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17214472452 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 136612147) (.split 20 (.miss 68322475) (.split 2 (.miss 272830669) (.split 25 (.miss 2516588256) (.split 34 (.miss 32212286976) (.hit 17214472452)))))) 0 17214472452 h (by decide +kernel) (by simp) hu hc
private theorem profile74 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17214474241 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 0 (.miss 272830669) (.split 34 (.miss 17209258012) (.split 11 (.miss 4305988118) (.split 20 (.miss 2153256462) (.split 25 (.miss 2516588256) (.hit 17214474241)))))) 0 17214474241 h (by decide +kernel) (by simp) hu hc
private theorem profile75 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17249075460 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 34177639) (.split 26 (.miss 68322475) (.split 8 (.miss 1090929049) (.split 21 (.miss 8609877018) (.split 34 (.miss 32212286976) (.hit 17249075460)))))) 0 17249075460 h (by decide +kernel) (by simp) hu hc
private theorem profile76 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17481894020 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 545595733) (.split 11 (.miss 8609877018) (.split 15 (.miss 9885351936) (.split 34 (.miss 32245284864) (.split 7 (.miss 1090929049) (.hit 17179904132)))))) 0 17481894020 h (by decide +kernel) (by simp) hu hc
private theorem profile77 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17481901121 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 10 (.miss 2153256462) (.split 15 (.miss 9885351936) (.split 34 (.miss 32245284864) (.split 0 (.miss 1090929049) (.split 13 (.miss 4305988118) (.hit 17179911169)))))) 0 17481901121 h (by decide +kernel) (by simp) hu hc
private theorem profile78 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17491362052 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 136612147) (.split 20 (.miss 68322475) (.split 34 (.miss 32212286976) (.split 2 (.split 23 (.miss 4305988118) (.split 16 (.split 25 (.miss 34177639) (.split 28 (.miss 272830669) (.hit 17491296512))) (.split 25 (.split 28 (.miss 2516588256) (.hit 17457807616)) (.hit 17222926592)))) (.split 25 (.split 28 (.miss 2516588256) (.split 16 (.split 23 (.miss 5010980864) (.hit 17457742084)) (.hit 17449419012))) (.hit 17214472452)))))) 0 17491362052 h (by decide +kernel) (by simp) hu hc
private theorem profile79 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17491363969 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 20 (.miss 2153256462) (.split 11 (.split 0 (.miss 136612147) (.split 34 (.miss 32212286976) (.split 25 (.miss 4999621472) (.split 7 (.miss 9865022880) (.split 23 (.miss 4305988118) (.hit 17222860929)))))) (.split 0 (.split 7 (.miss 1090929049) (.split 16 (.split 23 (.miss 545595733) (.split 25 (.miss 34177639) (.hit 42993792))) (.split 34 (.split 23 (.miss 17209258012) (.split 25 (.split 28 (.miss 34326183936) (.hit 277940352)) (.hit 42993792))) (.hit 17180985472)))) (.split 34 (.split 23 (.miss 17209258012) (.split 28 (.split 7 (.miss 19058946496) (.split 25 (.miss 34326183936) (.hit 42993792))) (.hit 277874689))) (.split 25 (.split 7 (.split 28 (.miss 2516588256) (.split 16 (.split 23 (.miss 5010980864) (.hit 277874689)) (.hit 17449420801))) (.split 16 (.split 23 (.miss 5010980864) (.hit 17189308545)) (.hit 17180985472))) (.hit 17214474241)))))) 0 17491363969 h (by decide +kernel) (by simp) hu hc
private theorem profile80 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17716775044 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 15 (.miss 2522578944) (.split 7 (.miss 1090929049) (.split 34 (.miss 32245284864) (.split 2 (.miss 2153256462) (.split 11 (.miss 8609877018) (.hit 17179904132)))))) 0 17716775044 h (by decide +kernel) (by simp) hu hc
private theorem profile81 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17717856384 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 136612147) (.split 20 (.miss 2153256462) (.split 7 (.miss 1090929049) (.split 16 (.miss 34177639) (.split 34 (.miss 17209258012) (.hit 17180985472)))))) 0 17717856384 h (by decide +kernel) (by simp) hu hc
private theorem profile82 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17783849090 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 1 (.miss 34177639) (.split 29 (.miss 545595733) (.split 34 (.miss 17209258012) (.split 7 (.miss 272830669) (.split 26 (.miss 2522578944) (.hit 17783849090)))))) 0 17783849090 h (by decide +kernel) (by simp) hu hc
private theorem profile83 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17783980034 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 1 (.miss 34177639) (.split 29 (.miss 545595733) (.split 34 (.miss 17209258012) (.split 17 (.miss 272830669) (.split 26 (.miss 2516588256) (.hit 17783980034)))))) 0 17783980034 h (by decide +kernel) (by simp) hu hc
private theorem profile84 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 17785946372 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 34177639) (.split 26 (.miss 68322475) (.split 21 (.miss 8609877018) (.split 8 (.miss 1090929049) (.split 34 (.miss 32212286976) (.hit 17249075460)))))) 0 17785946372 h (by decide +kernel) (by simp) hu hc
private theorem profile85 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19328467202 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 1090929049) (.split 16 (.miss 272830669) (.split 20 (.miss 9885351936) (.split 31 (.miss 2516588256) (.split 1 (.miss 4305988118) (.split 34 (.miss 17209258012) (.hit 19328467202))))))) 0 19328467202 h (by decide +kernel) (by simp) hu hc
private theorem profile86 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19328469120 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 136612147) (.split 16 (.miss 34177639) (.split 7 (.miss 1090929049) (.split 20 (.miss 9885351936) (.split 34 (.miss 17209258012) (.hit 17180985472)))))) 0 19328469120 h (by decide +kernel) (by simp) hu hc
private theorem profile87 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19336298760 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 4999621472) (.split 3 (.miss 272830669) (.split 31 (.miss 2516588256) (.split 15 (.miss 9885351936) (.split 23 (.split 19 (.miss 4305988118) (.split 34 (.miss 19088736256) (.hit 19327910152))) (.hit 2155905288)))))) 0 19336298760 h (by decide +kernel) (by simp) hu hc
private theorem profile88 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19336300676 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 8609877018) (.split 7 (.miss 1090929049) (.split 15 (.miss 9885351936) (.split 23 (.split 34 (.miss 19088736256) (.split 2 (.miss 545595733) (.hit 17179904132))) (.split 31 (.split 34 (.miss 34326183936) (.split 2 (.split 19 (.miss 2153256462) (.hit 17188817024)) (.hit 17179904132))) (.hit 2155907200)))))) 0 19336300676 h (by decide +kernel) (by simp) hu hc
private theorem profile89 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19396558881 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 0 (.miss 272830669) (.split 34 (.miss 17209258012) (.split 21 (.miss 4305988118) (.split 5 (.miss 4999621472) (.split 31 (.miss 2153256462) (.hit 19329450017)))))) 0 19396558881 h (by decide +kernel) (by simp) hu hc
private theorem profile90 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19396559108 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 34177639) (.split 8 (.miss 1090929049) (.split 21 (.miss 8609877018) (.split 26 (.miss 68322475) (.split 34 (.miss 19088736256) (.hit 17249075460)))))) 0 19396559108 h (by decide +kernel) (by simp) hu hc
private theorem profile91 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19898859650 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 272830669) (.split 1 (.miss 4305988118) (.split 29 (.miss 545595733) (.split 34 (.miss 17209258012) (.split 15 (.split 20 (.miss 9885351936) (.hit 17717788802)) (.hit 17716772994)))))) 0 19898859650 h (by decide +kernel) (by simp) hu hc
private theorem profile92 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19898859780 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 272830669) (.split 8 (.miss 1090929049) (.split 20 (.miss 8609877018) (.split 31 (.split 34 (.miss 32212286976) (.split 25 (.miss 2516588256) (.hit 17214472452))) (.split 29 (.split 34 (.miss 19088736256) (.split 15 (.split 25 (.miss 5010980864) (.hit 17214472452)) (.hit 19328434436))) (.hit 2685403396)))))) 0 19898859780 h (by decide +kernel) (by simp) hu hc
private theorem profile93 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19898861633 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 11 (.miss 4305988118) (.split 0 (.miss 1090929049) (.split 34 (.miss 17209258012) (.split 20 (.split 15 (.miss 9885351936) (.split 31 (.miss 2153256462) (.hit 19327387649))) (.split 25 (.split 6 (.split 31 (.miss 2516588256) (.split 15 (.split 29 (.miss 5010980864) (.hit 19865274369)) (.hit 19327387649))) (.split 15 (.split 29 (.miss 5010980864) (.hit 17717790785)) (.hit 17180952641))) (.hit 17214474241)))))) 0 19898861633 h (by decide +kernel) (by simp) hu hc
private theorem profile94 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19899940992 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 21 (.miss 136612147) (.split 7 (.miss 68322475) (.split 31 (.miss 2153256462) (.split 34 (.miss 17209258012) (.split 16 (.split 25 (.miss 34177639) (.split 29 (.miss 545595733) (.hit 19899875456))) (.split 25 (.split 29 (.miss 4999621472) (.hit 19866386560)) (.hit 19363070080))))))) 0 19899940992 h (by decide +kernel) (by simp) hu hc
private theorem profile95 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 19899941121 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 21 (.miss 4305988118) (.split 0 (.miss 68322475) (.split 31 (.miss 2153256462) (.split 8 (.miss 9865022880) (.split 34 (.miss 17209258012) (.hit 19329450241)))))) 0 19899941121 h (by decide +kernel) (by simp) hu hc
private theorem profile96 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 21474871428 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 1090929049) (.split 15 (.miss 2522578944) (.split 2 (.miss 545595733) (.split 34 (.miss 19088736256) (.split 11 (.miss 8609877018) (.hit 17179904132)))))) 0 21474871428 h (by decide +kernel) (by simp) hu hc
private theorem profile97 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 21475394561 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 0 (.miss 272830669) (.split 34 (.miss 17209258012) (.split 10 (.miss 8609877018) (.split 15 (.miss 9885351936) (.split 32 (.miss 4999621472) (.hit 21474870273)))))) 0 21475394561 h (by decide +kernel) (by simp) hu hc
private theorem profile98 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 21475885185 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 20 (.miss 2153256462) (.split 0 (.miss 34177639) (.split 32 (.miss 4305988118) (.split 7 (.miss 2516588256) (.split 34 (.miss 17209258012) (.hit 21475885185)))))) 0 21475885185 h (by decide +kernel) (by simp) hu hc
private theorem profile99 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 21475952768 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 7 (.miss 1090929049) (.split 16 (.miss 34177639) (.split 20 (.miss 2153256462) (.split 11 (.miss 136612147) (.split 34 (.miss 17209258012) (.hit 17180985472)))))) 0 21475952768 h (by decide +kernel) (by simp) hu hc
private theorem profile100 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 21509439748 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 8 (.miss 136612147) (.split 20 (.miss 68322475) (.split 2 (.miss 272830669) (.split 25 (.miss 2516588256) (.split 34 (.miss 19088736256) (.hit 17214472452)))))) 0 21509439748 h (by decide +kernel) (by simp) hu hc
private theorem profile101 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 21509441569 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 0 (.miss 272830669) (.split 34 (.miss 17209258012) (.split 20 (.miss 2153256462) (.split 5 (.split 11 (.miss 9865022880) (.split 25 (.miss 2516588256) (.hit 17214474241))) (.split 32 (.split 11 (.miss 4305988118) (.split 25 (.miss 5010980864) (.hit 17214474241))) (.hit 21475885089)))))) 0 21509441569 h (by decide +kernel) (by simp) hu hc
private theorem profile102 (h : BitVec 35) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) (hu : h &&& 21544042756 = h) : ∃ t ∈ templates, t &&& h = t := by
  exact cert_sound (.split 2 (.miss 34177639) (.split 26 (.miss 68322475) (.split 8 (.miss 1090929049) (.split 21 (.miss 8609877018) (.split 34 (.miss 19088736256) (.hit 17249075460)))))) 0 21544042756 h (by decide +kernel) (by simp) hu hc

theorem profile_classified (z h : BitVec 35) (hz : z ∈ profiles) (hu : h &&& z = h) (hc : ∀ f ∈ fiveMasks, h &&& f ≠ 0) : ∃ t ∈ templates, t &&& h = t := by
  simp only [profiles, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact profile0 h hc hu
  · exact profile1 h hc hu
  · exact profile2 h hc hu
  · exact profile3 h hc hu
  · exact profile4 h hc hu
  · exact profile5 h hc hu
  · exact profile6 h hc hu
  · exact profile7 h hc hu
  · exact profile8 h hc hu
  · exact profile9 h hc hu
  · exact profile10 h hc hu
  · exact profile11 h hc hu
  · exact profile12 h hc hu
  · exact profile13 h hc hu
  · exact profile14 h hc hu
  · exact profile15 h hc hu
  · exact profile16 h hc hu
  · exact profile17 h hc hu
  · exact profile18 h hc hu
  · exact profile19 h hc hu
  · exact profile20 h hc hu
  · exact profile21 h hc hu
  · exact profile22 h hc hu
  · exact profile23 h hc hu
  · exact profile24 h hc hu
  · exact profile25 h hc hu
  · exact profile26 h hc hu
  · exact profile27 h hc hu
  · exact profile28 h hc hu
  · exact profile29 h hc hu
  · exact profile30 h hc hu
  · exact profile31 h hc hu
  · exact profile32 h hc hu
  · exact profile33 h hc hu
  · exact profile34 h hc hu
  · exact profile35 h hc hu
  · exact profile36 h hc hu
  · exact profile37 h hc hu
  · exact profile38 h hc hu
  · exact profile39 h hc hu
  · exact profile40 h hc hu
  · exact profile41 h hc hu
  · exact profile42 h hc hu
  · exact profile43 h hc hu
  · exact profile44 h hc hu
  · exact profile45 h hc hu
  · exact profile46 h hc hu
  · exact profile47 h hc hu
  · exact profile48 h hc hu
  · exact profile49 h hc hu
  · exact profile50 h hc hu
  · exact profile51 h hc hu
  · exact profile52 h hc hu
  · exact profile53 h hc hu
  · exact profile54 h hc hu
  · exact profile55 h hc hu
  · exact profile56 h hc hu
  · exact profile57 h hc hu
  · exact profile58 h hc hu
  · exact profile59 h hc hu
  · exact profile60 h hc hu
  · exact profile61 h hc hu
  · exact profile62 h hc hu
  · exact profile63 h hc hu
  · exact profile64 h hc hu
  · exact profile65 h hc hu
  · exact profile66 h hc hu
  · exact profile67 h hc hu
  · exact profile68 h hc hu
  · exact profile69 h hc hu
  · exact profile70 h hc hu
  · exact profile71 h hc hu
  · exact profile72 h hc hu
  · exact profile73 h hc hu
  · exact profile74 h hc hu
  · exact profile75 h hc hu
  · exact profile76 h hc hu
  · exact profile77 h hc hu
  · exact profile78 h hc hu
  · exact profile79 h hc hu
  · exact profile80 h hc hu
  · exact profile81 h hc hu
  · exact profile82 h hc hu
  · exact profile83 h hc hu
  · exact profile84 h hc hu
  · exact profile85 h hc hu
  · exact profile86 h hc hu
  · exact profile87 h hc hu
  · exact profile88 h hc hu
  · exact profile89 h hc hu
  · exact profile90 h hc hu
  · exact profile91 h hc hu
  · exact profile92 h hc hu
  · exact profile93 h hc hu
  · exact profile94 h hc hu
  · exact profile95 h hc hu
  · exact profile96 h hc hu
  · exact profile97 h hc hu
  · exact profile98 h hc hu
  · exact profile99 h hc hu
  · exact profile100 h hc hu
  · exact profile101 h hc hu
  · exact profile102 h hc hu

end Rank142.Seven
