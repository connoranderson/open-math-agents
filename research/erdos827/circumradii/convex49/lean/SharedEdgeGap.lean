import Mathlib

/-! An exact arithmetic certificate for the shared-edge case omitted in
the proposed 37-point argument, using the circumdiameter-area formula. -/
namespace SharedEdgeGap
abbrev Pt := ℚ × ℚ

def x (i : Fin 5) : Pt :=
  match i.val with
  | 0 => (-2,0)
  | 1 => (2,0)
  | 2 => (1,3)
  | 3 => (1,-3)
  | _ => (4,5)
def sq (p q : Pt) : ℚ := (p.1-q.1)^2+(p.2-q.2)^2
def det (p q r : Pt) : ℚ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

def idx (i : Fin 10) : Fin 5 × Fin 5 × Fin 5 :=
  match i.val with
  | 0 => (0,1,2)
  | 1 => (0,1,3)
  | 2 => (0,1,4)
  | 3 => (0,2,3)
  | 4 => (0,2,4)
  | 5 => (0,3,4)
  | 6 => (1,2,3)
  | 7 => (1,2,4)
  | 8 => (1,3,4)
  | _ => (2,3,4)
def sites (i : Fin 10) : Finset (Fin 5) :=
  {(idx i).1,(idx i).2.1,(idx i).2.2}
def radSq (i : Fin 10) : ℚ :=
  let p:=x (idx i).1
  let q:=x (idx i).2.1
  let r:=x (idx i).2.2
  sq p q*sq p r*sq q r/(4*det p q r^2)

theorem all_triples : (Finset.univ.image sites)=(Finset.univ : Finset (Fin 5)).powersetCard 3 := by decide
theorem nondegenerate : ∀i : Fin 10,det (x (idx i).1) (x (idx i).2.1) (x (idx i).2.2) ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [det,idx,x]

def num (i : Fin 10) : ℕ :=
  match i.val with
  | 0 => 5
  | 1 => 5
  | 2 => 1769
  | 3 => 9
  | 4 => 793
  | 5 => 4453
  | 6 => 25
  | 7 => 1885
  | 8 => 10585
  | _ => 949
def den (i : Fin 10) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | 2 => 100
  | 3 => 1
  | 4 => 2
  | 5 => 242
  | 6 => 1
  | 7 => 242
  | 8 => 2
  | _ => 36

theorem table (i : Fin 10) : radSq i=(num i:ℚ)/(den i:ℚ) := by
  fin_cases i <;> norm_num [radSq,det,sq,idx,x,num,den]

theorem same_iff (i j : Fin 10) : radSq i=radSq j ↔ num i*den j=num j*den i := by
  have d : ∀k : Fin 10,den k≠0 := by decide
  rw [table,table,div_eq_div_iff (by exact_mod_cast d i) (by exact_mod_cast d j)]
  norm_cast

theorem pair_classification : ∀i j : Fin 10,i < j → (radSq i=radSq j ↔ i=0 ∧ j=1) := by
  simp_rw [same_iff]
  decide
theorem squared_radius : radSq 0=5 ∧ radSq 1=5 := by norm_num [table,num,den]

/-- The repeated squared radius has two common sites and every competing
single-apex pair has distinct squared radii. -/
theorem sole_shared_edge : (sites 0 ∩ sites 1 = {0,1}) ∧
    ∀i j : Fin 10, (sites i ∩ sites j).card=1 → radSq i≠radSq j := by
  simp only [ne_eq,same_iff]
  decide

/-- Every quartet contains two nondegenerate triples with distinct radii,
which rules out a common circle for that quartet. -/
theorem quartets : ∀Y ∈ (Finset.univ : Finset (Fin 5)).powersetCard 4,
    ∃i j : Fin 10,sites i⊆Y ∧ sites j⊆Y ∧ radSq i≠radSq j := by
  simp only [ne_eq,same_iff]
  decide
end SharedEdgeGap
#print axioms SharedEdgeGap.pair_classification
#print axioms SharedEdgeGap.sole_shared_edge
#print axioms SharedEdgeGap.quartets
