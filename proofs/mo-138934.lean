import OMAStatements.S_mo_138934

/-! David E. Speyer's counterexample in the comments to
https://mathoverflow.net/questions/138934 works whenever 1+A+B=0.
Over the rationals take A=1 and B=−2. -/

open Polynomial
open scoped NumberField

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138934.main) := by
  intro h
  obtain ⟨n,hn,hirr⟩ := h ℚ 1 (-2) one_ne_zero (by norm_num)
  have hdeg : ((X : ℚ[X])^n + (X + C (-2))).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rwa [natDegree_X_add_C, natDegree_X_pow]
  have hroot : ((X : ℚ[X])^n + (X + C (-2))).IsRoot 1 := by
    norm_num [IsRoot]
  have hirr' : Irreducible ((X : ℚ[X])^n + (X + C (-2))) := by
    simpa [add_assoc, map_ofNat] using hirr
  exact hirr'.not_isRoot_of_natDegree_ne_one (by rw [hdeg]; omega) hroot
