import SecondShellScalar
open Classical Finset
namespace AssocMarked
namespace RankThree
variable {α : Type*} [DecidableEq α]

def count (E : Finset (Finset α)) (T : Finset α) := (E.filter (·⊆T)).card
def connected (X : Finset α) (E : Finset (Finset α)) := (X.powersetCard 3).filter (fun T=>2≤count E T)

private theorem incidence (A E : Finset (Finset α)) :
    ∑T∈A,count E T=∑e∈E,(A.filter (e⊆·)).card := by
  unfold count
  simp only [card_filter]
  rw [sum_comm]

theorem sum_triples {X : Finset α} {E : Finset (Finset α)} (he : E⊆X.powersetCard 2) :
    ∑T∈X.powersetCard 3,count E T=E.card*(X.card-2) := by
  rw [incidence]
  calc
    _ = ∑_e∈E,(X.card-2) := by
      apply sum_congr rfl
      intro e ee
      obtain ⟨sub,card⟩:=mem_powersetCard.mp (he ee)
      rw [card_filter_powersetCard_subset e X 3 sub (by omega),card]
      simp
    _ = _ := by simp

theorem connected_twice {X : Finset α} {E : Finset (Finset α)} (he : E⊆X.powersetCard 2) :
    2*(connected X E).card ≤ (X.card-2)*E.card := by
  calc
    2*(connected X E).card = ∑_T∈connected X E,2 := by simp [Nat.mul_comm]
    _ ≤ ∑T∈connected X E,count E T := sum_le_sum (fun _ ht=>(mem_filter.mp ht).2)
    _ ≤ ∑T∈X.powersetCard 3,count E T := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (sum_triples he).trans (Nat.mul_comm _ _)

theorem connected_sparse {X : Finset α} {E : Finset (Finset α)}
    (localBound : ∀e∈E,((connected X E).filter (e⊆·)).card≤6) :
    (connected X E).card≤3*E.card := by
  have hi := calc
    2*(connected X E).card = ∑_T∈connected X E,2 := by simp [Nat.mul_comm]
    _ ≤ ∑T∈connected X E,count E T := sum_le_sum (fun _ ht=>(mem_filter.mp ht).2)
    _ = _ := incidence _ _
    _ ≤ ∑_e∈E,6 := sum_le_sum localBound
    _ = 6*E.card := by simp [Nat.mul_comm]
  omega

theorem second_log_of_faces {X : Finset α} {E : Finset (Finset α)} (he : E⊆X.powersetCard 2)
    (qmax : 2*E.card≤3*X.card)
    (localBound : ∀e∈E,((connected X E).filter (e⊆·)).card≤6) (s2 s3 : ℕ)
    (two : X.card.choose 2+E.card ≤ s2)
    (three : s3≤∑T∈X.powersetCard 3,(1+count E T+2*(if 2≤count E T then 1 else 0))) :
    X.card*s3 ≤ s2^2 := by
  apply second_shell_scalar X.card E.card (connected X E).card s2 s3 qmax
    (connected_sparse localBound) (connected_twice he) two
  apply three.trans
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_powersetCard,
    sum_triples he,←mul_sum,Finset.sum_boole]
  exact le_rfl

#print axioms second_log_of_faces
end RankThree
end AssocMarked
