import SmallFlipMetric
open Finset OMA.S_mo_511219 AssocCuts
namespace PolygonShell.FiniteCheck

def every {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) := ∀x∈S,p x
instance {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] :
    Decidable (every S p) := Finset.decidableDforallFinset

def someIn {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) := ∃x∈S,p x
instance {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] :
    Decidable (someIn S p) := by unfold someIn; infer_instance

def rowTest {n} (L S : Finset (Diag n)) :=
  every S (fun d=>d∈L ∧ every S (fun e=>¬Crosses d e)) ∧
  every L (fun d=>d∉S → someIn S (fun e=>Crosses d e))
instance {n} (L S : Finset (Diag n)) : Decidable (rowTest L S) := by unfold rowTest;infer_instance

theorem row_valid {n} {L S : Finset (Diag n)} (h : rowTest L S) : valid L S :=
  ⟨fun _ hx=>(h.1 _ hx).1, fun _ hx=>(h.1 _ hx).2,h.2⟩

def span (p : ℕ→Prop) (start len : ℕ) := ∀ k:Fin len,p (start+k.val)
instance (p : ℕ→Prop) [DecidablePred p] (start len : ℕ) : Decidable (span p start len) := by
  unfold span; infer_instance

theorem join {p : ℕ→Prop} {i n m : ℕ} (a : span p i n) (b : span p (i+n) m) : span p i (n+m) := by
  intro j
  by_cases low : j.val<n
  · exact a ⟨j.val,low⟩
  · have h := b ⟨j.val-n,by omega⟩
    change p (i+n+(j.val-n)) at h
    exact (show i+n+(j.val-n)=i+j.val by omega) ▸ h

theorem orbit_shell {n N} (C : Catalog n N) (rot ref : Fin N → Fin N)
    (rfix : ∀i k,s n (C.vertex (rot i)) k=s n (C.vertex i) k)
    (ffix : ∀i k,s n (C.vertex (ref i)) k=s n (C.vertex i) k)
    (r i : Fin N) (steps : ℕ) (mirror : Bool)
    (eq : rot^[steps] (if mirror then ref r else r)=i) (k : ℕ) :
    s n (C.vertex i) k=s n (C.vertex r) k := by
  have power (j : Fin N) (t : ℕ) : s n (C.vertex (rot^[t] j)) k=s n (C.vertex j) k := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',rfix,ih]
  rw [←eq,power]
  cases mirror
  · rfl
  · exact ffix r k
end PolygonShell.FiniteCheck
