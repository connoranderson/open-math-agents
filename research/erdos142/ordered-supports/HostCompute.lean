import HostDefs

namespace Rank142.Seven

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem level1 : check2 1 = true := by decide +kernel

private theorem level2 : check2 2 = true := by decide +kernel

private theorem level3 : check2 3 = true := by decide +kernel

private theorem level4 : check2 4 = true := by decide +kernel

private theorem level5 : check2 5 = true := by decide +kernel

private theorem level6 : check2 6 = true := by decide +kernel

private theorem level7 : check2 7 = true := by decide +kernel

private theorem level8 : check2 8 = true := by decide +kernel

private theorem level9 : check2 9 = true := by decide +kernel

private theorem level10 : check2 10 = true := by decide +kernel

private theorem level11 : check2 11 = true := by decide +kernel

private theorem level12 : check2 12 = true := by decide +kernel

private theorem level13 : check2 13 = true := by decide +kernel

private theorem level14 : check2 14 = true := by decide +kernel

private theorem level15 : check2 15 = true := by decide +kernel

private theorem level16 : check2 16 = true := by decide +kernel

private theorem level17 : check2 17 = true := by decide +kernel

private theorem level18 : check2 18 = true := by decide +kernel

private theorem level19 : check2 19 = true := by decide +kernel

private theorem level20 : check2 20 = true := by decide +kernel

private theorem level21 : check2 21 = true := by decide +kernel

private theorem level22 : check2 22 = true := by decide +kernel

private theorem level23 : check2 23 = true := by decide +kernel

private theorem level24 : check2 24 = true := by decide +kernel

private theorem level25 : check2 25 = true := by decide +kernel

private theorem level26 : check2 26 = true := by decide +kernel

private theorem level27 : check2 27 = true := by decide +kernel

theorem hosts_checked : check1 = true := by
  unfold check1
  apply List.all_eq_true.mpr
  intro a ha
  have ha := List.mem_range'_1.mp ha
  change 1 ≤ a ∧ a < 28 at ha
  obtain ⟨h1,h2⟩ := ha
  interval_cases a
  · exact level1
  · exact level2
  · exact level3
  · exact level4
  · exact level5
  · exact level6
  · exact level7
  · exact level8
  · exact level9
  · exact level10
  · exact level11
  · exact level12
  · exact level13
  · exact level14
  · exact level15
  · exact level16
  · exact level17
  · exact level18
  · exact level19
  · exact level20
  · exact level21
  · exact level22
  · exact level23
  · exact level24
  · exact level25
  · exact level26
  · exact level27

end Rank142.Seven
