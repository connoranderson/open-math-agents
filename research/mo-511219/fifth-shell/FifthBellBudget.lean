import LinearShellCoefficients

namespace PolygonShell.FifthBell
noncomputable section

def mon (v : ℕ→ℝ) (js : List ℕ) := (js.map v).prod
private def values (v : ℕ→ℝ) : List (ℤ×List ℕ)→ℝ
  | []=>0
  | (c,js)::xs => (c:ℝ)*mon v js+values v xs
def budget (v : ℕ→ℝ) : List (ℤ×List ℕ)→ℝ
  | []=>0
  | (c,js)::xs => |(c:ℝ)| * mon v js+budget v xs

private theorem mon_le {cap : ℕ→ℝ} {v : ℕ→ℝ} (bound : ∀j, |v j| ≤ cap j) (js : List ℕ) : |mon v js| ≤ mon cap js := by
  induction js with
  | nil => simp [mon]
  | cons i js ih =>
    change |v i*mon v js| ≤ cap i*mon cap js
    rw [abs_mul]
    exact mul_le_mul (bound i) ih (abs_nonneg _) ((abs_nonneg _).trans (bound i))

private theorem values_le {cap : ℕ→ℝ} {v : ℕ→ℝ} (bound : ∀j, |v j| ≤ cap j) (l : List (ℤ×List ℕ)) :
    |values v l| ≤ budget cap l := by
  induction l with
  | nil => simp [values,budget]
  | cons t l ih =>
    obtain ⟨c,js⟩:=t
    dsimp only [values,budget]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (mon_le bound js) (abs_nonneg _)) ih

def terms : List (ℤ×List ℕ) := [(15,[1]),(90,[1,1]),(-120,[3]),(240,[1,2]),(-432,[4]),(150,[1,1,1]),(600,[2,2]),(-600,[5]),(-1440,[1,4]),(2400,[2,3]),(225,[1,1,1,1]),(-1200,[1,2,2]),(-3600,[1,5]),(2700,[3,3]),(1200,[1,1,1,2]),(2160,[1,1,4]),(-1600,[2,2,2]),(-4800,[2,5]),(4320,[3,4]),(-225,[1,1,1,1,1]),(-1800,[1,1,1,3]),(1800,[1,1,2,2]),(-1800,[1,1,5]),(5760,[1,2,4]),(-2700,[1,3,3]),(-1200,[2,2,3]),(-3600,[3,5]),(3456,[4,4])]

theorem fifth_strict_of_budget (cap : ℕ→ℝ) (estimate : budget cap terms<1) (a b : ℕ→ℝ) (a0 : a 0=1) (b0 : b 0=1) (bound : ∀j, |b j| ≤ cap j)
    (rec : ∀ k : ℕ, k ≤ 5 → ((k:ℝ)+1)*a (k+1)=LinearShell.convolution b a 0 k) : a 4*a 6<a 5^2 := by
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
  have equality : 86400*(a 5^2-a 4*a 6)=1+values b terms := by
    rw [h4,h5,h6]
    norm_num only [terms,values,mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_ofNat]
    ring
  have mag:=(values_le bound terms).trans_lt estimate
  have lo:=(abs_lt.mp mag).1
  linarith only [equality,lo]

end
end PolygonShell.FifthBell
#print axioms PolygonShell.FifthBell.fifth_strict_of_budget
