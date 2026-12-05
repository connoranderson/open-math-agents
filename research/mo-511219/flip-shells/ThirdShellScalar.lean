import Mathlib

/-! The scalar inequality for the third flip-distance shell, following
qingzhumengxiao's IsItSolved 2612.00723. Nonnegative-coefficient polynomials
replace the finite enumeration for sizes 10 through 99. -/
namespace AssocThird

def c2 (d : ℚ) := d*(d-1)/2
def c3 (d : ℚ) := d*(d-1)*(d-2)/6
def c4 (d : ℚ) := d*(d-1)*(d-2)*(d-3)/24
def pairs (d b : ℚ) := d-1+b
def paths (d b : ℚ) := d-2+3*b
def second (d b : ℚ) := c2 d+pairs d b
def baseThird (d b : ℚ) := c3 d+(d-2)*pairs d b-b
def baseFourth (d b : ℚ) := c4 d+c2 (d-2)*pairs d b+c2 (pairs d b)+10*paths d b-2*b-(d-3)*b
def gap (d b : ℚ) := baseThird d b^2-second d b*baseFourth d b
def slope (d b : ℚ) := 2*baseThird d b-(d-3)*second d b

private theorem gap0 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 0 := by
  have identity : 144 * (gap (10+u) 0) = 1 * u^6 + 63 * u^5 + 1693 * u^4 + 23625 * u^3 + 174562 * u^2 + 627768 * u^1 + 813888 := by
    unfold gap baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 0) := by rw [identity]; positivity
  linarith

private theorem gap1 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 1 := by
  have identity : 144 * (gap (10+u) 1) = 1 * u^6 + 63 * u^5 + 1699 * u^4 + 23973 * u^3 + 178444 * u^2 + 622668 * u^1 + 665424 := by
    unfold gap baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 1) := by rw [identity]; positivity
  linarith

private theorem gap2 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 2 := by
  have identity : 144 * (gap (10+u) 2) = 1 * u^6 + 63 * u^5 + 1705 * u^4 + 24321 * u^3 + 182398 * u^2 + 617928 * u^1 + 506304 := by
    unfold gap baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 2) := by rw [identity]; positivity
  linarith

private theorem gap3 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 3 := by
  have identity : 144 * (gap (10+u) 3) = 1 * u^6 + 63 * u^5 + 1711 * u^4 + 24669 * u^3 + 186424 * u^2 + 613548 * u^1 + 336096 := by
    unfold gap baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 3) := by rw [identity]; positivity
  linarith

private theorem gap4 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 4 := by
  have identity : 144 * (gap (10+u) 4) = 1 * u^6 + 63 * u^5 + 1717 * u^4 + 25017 * u^3 + 190522 * u^2 + 609528 * u^1 + 154368 := by
    unfold gap baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 4) := by rw [identity]; positivity
  linarith

private theorem gap5 (u v : ℚ) (hu : 0≤u) (hv : 0≤v) : 0 < gap (11+2*v+u) (5+v) := by
  have identity : 144 * (gap (11+2*v+u) (5+v)) = 1 * u^6 + 12 * u^5 * v^1 + 69 * u^5 + 60 * u^4 * v^2 + 696 * u^4 * v^1 + 2053 * u^4 + 160 * u^3 * v^3 + 2808 * u^3 * v^2 + 16796 * u^3 * v^1 + 32907 * u^3 + 240 * u^2 * v^4 + 5664 * u^2 * v^3 + 51540 * u^2 * v^2 + 202728 * u^2 * v^1 + 281770 * u^2 + 192 * u^1 * v^5 + 5712 * u^1 * v^4 + 70304 * u^1 * v^3 + 416280 * u^1 * v^2 + 1133080 * u^1 * v^1 + 1078560 * u^1 + 64 * v^6 + 2304 * v^5 + 35968 * v^4 + 284832 * v^3 + 1133104 * v^2 + 1958400 * v^1 + 788400 := by
    unfold gap baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (11+2*v+u) (5+v)) := by rw [identity]; positivity
  linarith

private theorem gap_positive (d b : ℕ) (hd : 10≤d) (bound : 2*b+1≤d) : 0 < gap (d:ℚ) (b:ℚ) := by
  by_cases hb : b≤4
  · have du : (0:ℚ) ≤ (d:ℚ)-10 := sub_nonneg.mpr (by exact_mod_cast hd)
    have du2 : 10+((d:ℚ)-10)=(d:ℚ) := by ring
    interval_cases b
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using gap0 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using gap1 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using gap2 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using gap3 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using gap4 ((d:ℚ)-10) du
  · let u : ℚ := d-2*(b:ℚ)-1
    let v : ℚ := b-5
    have hu : 0≤u := by
      dsimp [u]
      have h : 2*(b:ℚ)+1≤d := by exact_mod_cast bound
      linarith
    have hv : 0≤v := by
      dsimp [v]
      have h : (5:ℚ)≤b := by exact_mod_cast (show 5≤b by omega)
      linarith
    have ed : 11+2*v+u=(d:ℚ) := by dsimp [u,v]; ring
    have eb : 5+v=(b:ℚ) := by dsimp [v]; ring
    simpa only [ed,eb] using gap5 u v hu hv

private theorem endpoint0 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 0 + 2*paths (10+u) 0*slope (10+u) 0 := by
  have identity : 144 * (gap (10+u) 0 + 2*paths (10+u) 0*slope (10+u) 0) = 1 * u^6 + 63 * u^5 + 1645 * u^4 + 22377 * u^3 + 163954 * u^2 + 599928 * u^1 + 827712 := by
    unfold gap slope baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 0 + 2*paths (10+u) 0*slope (10+u) 0) := by rw [identity]; positivity
  linarith

private theorem endpoint1 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 1 + 2*paths (10+u) 1*slope (10+u) 1 := by
  have identity : 144 * (gap (10+u) 1 + 2*paths (10+u) 1*slope (10+u) 1) = 1 * u^6 + 63 * u^5 + 1651 * u^4 + 22581 * u^3 + 165532 * u^2 + 588924 * u^1 + 706608 := by
    unfold gap slope baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 1 + 2*paths (10+u) 1*slope (10+u) 1) := by rw [identity]; positivity
  linarith

private theorem endpoint2 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 2 + 2*paths (10+u) 2*slope (10+u) 2 := by
  have identity : 144 * (gap (10+u) 2 + 2*paths (10+u) 2*slope (10+u) 2) = 1 * u^6 + 63 * u^5 + 1657 * u^4 + 22785 * u^3 + 167182 * u^2 + 580008 * u^1 + 586944 := by
    unfold gap slope baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 2 + 2*paths (10+u) 2*slope (10+u) 2) := by rw [identity]; positivity
  linarith

private theorem endpoint3 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 3 + 2*paths (10+u) 3*slope (10+u) 3 := by
  have identity : 144 * (gap (10+u) 3 + 2*paths (10+u) 3*slope (10+u) 3) = 1 * u^6 + 63 * u^5 + 1663 * u^4 + 22989 * u^3 + 168904 * u^2 + 573180 * u^1 + 468288 := by
    unfold gap slope baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 3 + 2*paths (10+u) 3*slope (10+u) 3) := by rw [identity]; positivity
  linarith

private theorem endpoint4 (u : ℚ) (hu : 0≤u) : 0 < gap (10+u) 4 + 2*paths (10+u) 4*slope (10+u) 4 := by
  have identity : 144 * (gap (10+u) 4 + 2*paths (10+u) 4*slope (10+u) 4) = 1 * u^6 + 63 * u^5 + 1669 * u^4 + 23193 * u^3 + 170698 * u^2 + 568440 * u^1 + 350208 := by
    unfold gap slope baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (10+u) 4 + 2*paths (10+u) 4*slope (10+u) 4) := by rw [identity]; positivity
  linarith

private theorem endpoint5 (u v : ℚ) (hu : 0≤u) (hv : 0≤v) : 0 < gap (11+2*v+u) (5+v) + 2*paths (11+2*v+u) (5+v)*slope (11+2*v+u) (5+v) := by
  have identity : 144 * (gap (11+2*v+u) (5+v) + 2*paths (11+2*v+u) (5+v)*slope (11+2*v+u) (5+v)) = 1 * u^6 + 12 * u^5 * v^1 + 69 * u^5 + 60 * u^4 * v^2 + 696 * u^4 * v^1 + 2005 * u^4 + 160 * u^3 * v^3 + 2808 * u^3 * v^2 + 16268 * u^3 * v^1 + 30747 * u^3 + 240 * u^2 * v^4 + 5664 * u^2 * v^3 + 49524 * u^2 * v^2 + 187032 * u^2 * v^1 + 253450 * u^2 + 192 * u^1 * v^5 + 5712 * u^1 * v^4 + 67040 * u^1 * v^3 + 380280 * u^1 * v^2 + 1016632 * u^1 * v^1 + 988128 * u^1 + 64 * v^6 + 2304 * v^5 + 34048 * v^4 + 258336 * v^3 + 1020400 * v^2 + 1858752 * v^1 + 995760 := by
    unfold gap slope baseThird second baseFourth paths pairs c2 c3 c4
    ring
  have positive : 0 < 144 * (gap (11+2*v+u) (5+v) + 2*paths (11+2*v+u) (5+v)*slope (11+2*v+u) (5+v)) := by rw [identity]; positivity
  linarith

private theorem endpoint_positive (d b : ℕ) (hd : 10≤d) (bound : 2*b+1≤d) : 0 < gap (d:ℚ) (b:ℚ) + 2*paths (d:ℚ) (b:ℚ)*slope (d:ℚ) (b:ℚ) := by
  by_cases hb : b≤4
  · have du : (0:ℚ) ≤ (d:ℚ)-10 := sub_nonneg.mpr (by exact_mod_cast hd)
    have du2 : 10+((d:ℚ)-10)=(d:ℚ) := by ring
    interval_cases b
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using endpoint0 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using endpoint1 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using endpoint2 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using endpoint3 ((d:ℚ)-10) du
    · simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, du2] using endpoint4 ((d:ℚ)-10) du
  · let u : ℚ := d-2*(b:ℚ)-1
    let v : ℚ := b-5
    have hu : 0≤u := by
      dsimp [u]
      have h : 2*(b:ℚ)+1≤d := by exact_mod_cast bound
      linarith
    have hv : 0≤v := by
      dsimp [v]
      have h : (5:ℚ)≤b := by exact_mod_cast (show 5≤b by omega)
      linarith
    have ed : 11+2*v+u=(d:ℚ) := by dsimp [u,v]; ring
    have eb : 5+v=(b:ℚ) := by dsimp [v]; ring
    simpa only [ed,eb] using endpoint5 u v hu hv


theorem strict_of_bounds (d b : ℕ) (E s₂ s₃ s₄ : ℚ)
    (hd : 10≤d) (bound : 2*b+1≤d) (low : -(b:ℚ)≤E)
    (high : E≤2*paths d b-b)
    (two : s₂=second d b) (three : s₃=baseThird d b+(E+b))
    (four : s₄≤baseFourth d b+((d:ℚ)-3)*(E+b)) : s₂*s₄<s₃^2 := by
  let t : ℚ := E+b
  have lo : 0≤t := by dsimp [t]; linarith
  have hi : t≤2*paths d b := by dsimp [t]; linarith
  have pos := gap_positive d b hd bound
  have ep := endpoint_positive d b hd bound
  have lin : 0 < gap d b + t*slope d b := by
    by_cases h : 0 ≤ slope d b
    · linarith [mul_nonneg lo h]
    · have le := mul_le_mul_of_nonpos_right hi (le_of_not_ge h)
      linarith
  have bd : (10:ℚ)≤d := by exact_mod_cast hd
  have nn : 0 ≤ second d b := by
    unfold second c2 pairs
    have non : 0≤(d:ℚ)*((d:ℚ)-1) := mul_nonneg (by positivity) (by linarith)
    linarith [show (0:ℚ)≤b by positivity]
  have upper := mul_le_mul_of_nonneg_left four (show 0 ≤ s₂ by rw [two]; exact nn)
  rw [two] at upper
  rw [two,three]
  change 0 < gap d b + (E+b)*slope d b at lin
  unfold gap slope at lin
  nlinarith [sq_nonneg (E+(b:ℚ))]

end AssocThird
#print axioms AssocThird.strict_of_bounds
