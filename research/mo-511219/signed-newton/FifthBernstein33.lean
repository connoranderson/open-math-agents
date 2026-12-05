import FifthBernstein33B0
import FifthBernstein33B1
import FifthBernstein33B2
import FifthBernstein33B3
import FifthBernstein33B4
import FifthBernstein33B5
namespace PolygonShell.FifthBernstein33
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
def shifted (x:ℕ→ℝ):ℝ:=1023749134765280451-563754759238440000*x 5-346167385486560000*x 4+12227884416000000*x 4^2-121895091493560000*x 3-19655638912800000*x 3*x 5+16813341072000000*x 3*x 4+11559171987000000*x 3^2+28207497542400000*x 2-72829314708480000*x 2*x 5+28815379084800000*x 2*x 3+21404606192640000*x 2^2-209757081600000*x 2^2*x 3-777205186560000*x 2^3+383944404373299000*x 1-225315692379360000*x 1*x 5-66604428316800000*x 1*x 4+737427240000000*x 1*x 3-700555878000000*x 1*x 3^2+32755803860736000*x 1*x 2+3775627468800000*x 1*x 2*x 4-2404478545920000*x 1*x 2^2+52581528739476000*x 1^2-6827748253920000*x 1^2*x 5+5840423740800000*x 1^2*x 4-273236198400000*x 1^2*x 2+218588958720000*x 1^2*x 2^2+4909286008440000*x 1^3-324467985600000*x 1^3*x 3+601119636480000*x 1^3*x 2+464928468840000*x 1^4-28177482960000*x 1^5
theorem shifted_pos (x:ℕ→ℝ) (lo:∀j,0≤x j) (hi:∀j,x j≤1) : 0 ≤ shifted x := by
  have cert : shifted x=p0 x*(1-x 1)^5+p1 x*(x 1)^1*(1-x 1)^4+p2 x*(x 1)^2*(1-x 1)^3+p3 x*(x 1)^3*(1-x 1)^2+p4 x*(x 1)^4*(1-x 1)^1+p5 x*(x 1)^5 := by unfold shifted p0 p1 p2 p3 p4 p5;ring
  rw [cert]
  have comp:0≤1-x 1:=sub_nonneg.mpr (hi 1)
  have x1:=lo 1
  have h0:0≤p0 x:=p0_pos x lo hi
  have h1:0≤p1 x:=p1_pos x lo hi
  have h2:0≤p2 x:=p2_pos x lo hi
  have h3:0≤p3 x:=p3_pos x lo hi
  have h4:0≤p4 x:=p4_pos x lo hi
  have h5:0≤p5 x:=p5_pos x lo hi
  positivity
theorem fifth_strict (a b:ℕ→ℝ) (a0:a 0=1) (b0:b 0=1)
    (bound1 : (0:ℝ)≤33^1*b 1 ∧ 33^1*b 1≤2)
    (bound2 : (-10:ℝ)≤33^2*b 2 ∧ 33^2*b 2≤6)
    (bound3 : (-100:ℝ)≤33^3*b 3 ∧ 33^3*b 3≤90)
    (bound4 : (-4500:ℝ)≤33^4*b 4 ∧ 33^4*b 4≤1200)
    (bound5 : (-250295:ℝ)≤33^5*b 5 ∧ 33^5*b 5≤13583)
    (rec:∀k:ℕ,k≤5→((k:ℝ)+1)*a (k+1)=LinearShell.convolution b a 0 k) : a 4*a 6<a 5^2 := by
  have h1 : a 1=(1)/1 := by
    have e:=rec 0 (by decide)
    norm_num [LinearShell.convolution,a0,b0] at e
    linear_combination (1/1:ℝ)*e
  have h2 : a 2=(1+(b 1))/2 := by
    have e:=rec 1 (by decide)
    norm_num [LinearShell.convolution,a0,b0,h1] at e
    linear_combination (1/2:ℝ)*e
  have h3 : a 3=(1+3*(b 1)+2*(b 2))/6 := by
    have e:=rec 2 (by decide)
    norm_num [LinearShell.convolution,a0,b0,h1,h2] at e
    linear_combination (1/3:ℝ)*e
  have h4 : a 4=(1+6*(b 1)+8*(b 2)+3*(b 1)^2+6*(b 3))/24 := by
    have e:=rec 3 (by decide)
    norm_num [LinearShell.convolution,a0,b0,h1,h2,h3] at e
    linear_combination (1/4:ℝ)*e
  have h5 : a 5=(1+10*(b 1)+20*(b 2)+15*(b 1)^2+30*(b 3)+20*(b 1)*(b 2)+24*(b 4))/120 := by
    have e:=rec 4 (by decide)
    norm_num [LinearShell.convolution,a0,b0,h1,h2,h3,h4] at e
    linear_combination (1/5:ℝ)*e
  have h6 : a 6=(1+15*(b 1)+40*(b 2)+45*(b 1)^2+90*(b 3)+120*(b 1)*(b 2)+144*(b 4)+15*(b 1)^3+90*(b 1)*(b 3)+40*(b 2)^2+120*(b 5))/720 := by
    have e:=rec 5 (by decide)
    norm_num [LinearShell.convolution,a0,b0,h1,h2,h3,h4,h5] at e
    linear_combination (1/6:ℝ)*e
  let x (i:ℕ):ℝ:=match i with
    | 1 => (33^1*b 1-(0))/2
    | 2 => (33^2*b 2-(-10))/16
    | 3 => (33^3*b 3-(-100))/190
    | 4 => (33^4*b 4-(-4500))/5700
    | 5 => (33^5*b 5-(-250295))/263878
    | _=>0
  have cube (i:ℕ) : 0≤x i ∧ x i≤1 := by
    by_cases t:i≤5
    · interval_cases i <;> norm_num [x] at * <;> constructor <;> linarith
    · have z : x i=0 := by
        rw [show i=(i-6)+6 by omega]
        rfl
      rw [z];norm_num
  have upper:=shifted_pos x (fun j=>(cube j).1) (fun j=>(cube j).2)
  have eq : 100*(33:ℝ)^10*86400*(a 5^2-a 4*a 6)-(33:ℝ)^10=shifted x := by
    rw [h4,h5,h6]
    unfold shifted
    simp only [x]
    ring
  linarith only [upper,eq]
end
end PolygonShell.FifthBernstein33
#print axioms PolygonShell.FifthBernstein33.fifth_strict
