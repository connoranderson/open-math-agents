import CleanGeometry
open Classical Finset OMA.S_mo_511219 EarDistance AssocCuts
namespace AssocContraction

def projectDiag {n m : ℕ} (f : Fin n →o Fin m) (d : Diag n) : Diag m := (f d.1,f d.2)

noncomputable def projectFinset {n m : ℕ} (f : Fin n →o Fin m) (S : Finset (Diag n)) : Finset (Diag m) :=
  (S.image (projectDiag f)).filter (IsDiag m)

/-- Identify boundary vertices i and i+1. -/
def collapse {n : ℕ} (i : Fin n) : Fin (n+1) →o Fin n := i.predAboveOrderHom

def lower {n : ℕ} (i x : Fin n) : Fin (n+1) :=
  ⟨if x.val ≤ i.val then x.val else x.val+1,by have := x.isLt;split_ifs <;> omega⟩
def upper {n : ℕ} (i x : Fin n) : Fin (n+1) :=
  ⟨if x.val < i.val then x.val else x.val+1,by have := x.isLt;split_ifs <;> omega⟩

@[simp] theorem collapse_val {n : ℕ} (i : Fin n) (x : Fin (n+1)) :
    (collapse i x).val=if x.val ≤ i.val then x.val else x.val-1 := by
  change (i.predAbove x).val=_
  by_cases h : x.val ≤ i.val
  · rw [if_pos h,Fin.predAbove_of_le_castSucc i x h];rfl
  · rw [if_neg h,Fin.predAbove_of_castSucc_lt i x (show i.castSucc < x from Nat.lt_of_not_ge h)];rfl
@[simp] theorem lower_val {n : ℕ} (i x : Fin n) :
    (lower i x).val=if x.val ≤ i.val then x.val else x.val+1 := rfl
@[simp] theorem upper_val {n : ℕ} (i x : Fin n) :
    (upper i x).val=if x.val < i.val then x.val else x.val+1 := rfl

@[simp] theorem collapse_lower {n : ℕ} (i x : Fin n) : collapse i (lower i x)=x := by
  apply Fin.ext
  simp only [collapse_val,lower_val]
  split_ifs <;> omega

@[simp] theorem collapse_upper {n : ℕ} (i x : Fin n) : collapse i (upper i x)=x := by
  apply Fin.ext
  simp only [collapse_val,upper_val]
  split_ifs <;> omega

theorem mem_project {n m : ℕ} (f : Fin n →o Fin m) (S : Finset (Diag n)) (d : Diag m) :
    d∈projectFinset f S ↔ (∃e∈S,projectDiag f e=d) ∧ IsDiag m d := by
  simp [projectFinset]

theorem reflects_cross {n m : ℕ} (f : Fin n →o Fin m) {e h : Diag n}
    (hit : Crosses (projectDiag f e) (projectDiag f h)) : Crosses e h := by
  have back {x y : Fin n} (ord : f x < f y) : x < y := by
    by_contra! h
    exact (not_le_of_gt ord) (f.monotone h)
  rcases hit with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact Or.inl ⟨back a,back b,back c⟩
  · exact Or.inr ⟨back a,back b,back c⟩

private theorem below {n : ℕ} (i x : Fin n) (z : Fin (n+1)) :
    collapse i z < x ↔ z < lower i x := by
  simp only [Fin.lt_def,collapse_val,lower_val]
  split_ifs <;> omega

private theorem above {n : ℕ} (i x : Fin n) (z : Fin (n+1)) :
    x < collapse i z ↔ upper i x < z := by
  simp only [Fin.lt_def,collapse_val,upper_val]
  split_ifs <;> omega

private theorem project_cross {n : ℕ} (i a b : Fin n) (x y : Fin (n+1)) :
    Crosses (a,b) (projectDiag (collapse i) (x,y)) ↔
      ((upper i a < x ∧ x < lower i b ∧ upper i b < y) ∨
        (x < lower i a ∧ upper i a < y ∧ y < lower i b)) := by
  simp only [Crosses,projectDiag,above,below]

private theorem same {n : ℕ} (i x : Fin n) (ne : x≠i) : lower i x=upper i x := by
  apply Fin.ext
  have d:=Fin.val_ne_of_ne ne
  simp only [lower_val,upper_val]
  split_ifs <;> omega

private theorem consecutive {n : ℕ} (i x : Fin n) : (upper i x).val ≤ (lower i x).val+1 := by
  simp only [lower_val,upper_val]
  split_ifs <;> omega

private theorem blockers_cross {n : ℕ} (i a b : Fin n) (ab : a < b) {s t : Diag (n+1)}
    (ls : Crosses (lower i a,lower i b) s) (ut : Crosses (upper i a,upper i b) t)
    (ns : ¬Crosses (a,b) (projectDiag (collapse i) s))
    (nt : ¬Crosses (a,b) (projectDiag (collapse i) t)) : Crosses s t := by
  rcases s with ⟨s,v⟩;rcases t with ⟨t,w⟩
  rw [project_cross] at ns nt
  simp only [Crosses,Fin.lt_def] at ls ut ns nt ⊢
  have ga:=consecutive i a
  have gb:=consecutive i b
  by_cases ai : a=i
  · have bi : b≠i := ai ▸ ab.ne.symm
    rw [same i b bi] at ls ns nt gb
    omega
  · rw [same i a ai] at ls ns nt ga
    omega

theorem crossing_witness {n : ℕ} {d : Diag n} (ok : IsDiag n d) :
    ∃h : Diag n,Crosses d h := by
  rcases d with ⟨a,b⟩
  change a.val+2 ≤ b.val ∧ ¬(a.val=0 ∧ b.val+1=n) at ok
  let x : Fin n := ⟨a.val+1,by omega⟩
  by_cases last : b.val+1=n
  · let y : Fin n := ⟨a.val-1,by omega⟩
    refine ⟨(y,x),Or.inr ⟨?_,?_,?_⟩⟩ <;> simp only [Fin.lt_def,x,y] <;> omega
  · let y : Fin n := ⟨b.val+1,by omega⟩
    refine ⟨(x,y),Or.inl ⟨?_,?_,?_⟩⟩ <;> simp only [Fin.lt_def,x,y] <;> omega

private theorem strict_lift_valid {n m : ℕ} (f : Fin n → Fin m) (inc : StrictMono f)
    {a b : Fin n} (d : IsDiag n (a,b)) : IsDiag m (f a,f b) := by
  obtain ⟨⟨x,y⟩,c⟩:=crossing_witness d
  apply valid_of_cross (g:=(f x,f y))
  rcases c with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact .inl ⟨inc a,inc b,inc c⟩
  · exact .inr ⟨inc a,inc b,inc c⟩

private theorem lift_valid {n : ℕ} (i a b : Fin n) (d : IsDiag n (a,b)) :
    IsDiag (n+1) (lower i a,lower i b) ∧ IsDiag (n+1) (upper i a,upper i b) := by
  constructor
  · apply strict_lift_valid (lower i) _ d
    intro x y h
    simp only [Fin.lt_def,lower_val] at h ⊢
    split_ifs <;> omega
  · apply strict_lift_valid (upper i) _ d
    intro x y h
    simp only [Fin.lt_def,upper_val] at h ⊢
    split_ifs <;> omega

theorem project_valid {n : ℕ} (i : Fin n) (U : Tri (n+1)) :
    IsTriangulation n (projectFinset (collapse i) U.val) := by
  classical
  let f:=collapse i
  change IsTriangulation n (projectFinset f U.val)
  refine ⟨fun d hd=>((mem_project ..).mp hd).2,?_,?_⟩
  · intro d hd e he cross
    obtain ⟨⟨a,au,rfl⟩,_⟩:=(mem_project ..).mp hd
    obtain ⟨⟨b,bu,rfl⟩,_⟩:=(mem_project ..).mp he
    exact U.prop.2.1 _ au _ bu (reflects_cross f cross)
  · rintro ⟨a,b⟩ ok miss
    by_contra! none
    have nocross (z) (zu : z∈U.val) : ¬Crosses (a,b) (projectDiag f z) := by
      intro c
      apply none (projectDiag f z) ((mem_project ..).mpr ⟨⟨z,zu,rfl⟩,valid_of_cross c.symm⟩) c
    have missing {z : Diag (n+1)} (maps : projectDiag f z=(a,b)) : z∉U.val :=
      fun h=>miss ((mem_project ..).mpr ⟨⟨z,h,maps⟩,ok⟩)
    obtain ⟨vl,vu⟩:=lift_valid i a b ok
    obtain ⟨s,su,ls⟩:=U.prop.2.2 _ vl (missing (by simp [f,projectDiag]))
    obtain ⟨t,tu,ut⟩:=U.prop.2.2 _ vu (missing (by simp [f,projectDiag]))
    exact U.prop.2.1 _ su _ tu (blockers_cross i a b (by have h:=ok.1;change a.val+2 ≤ b.val at h;change a.val < b.val;omega)
      ls ut (nocross s su) (nocross t tu))

noncomputable def contract {n : ℕ} (i : Fin n) (U : Tri (n+1)) : Tri n :=
  ⟨projectFinset (collapse i) U.val,project_valid i U⟩

#print axioms project_valid
end AssocContraction
