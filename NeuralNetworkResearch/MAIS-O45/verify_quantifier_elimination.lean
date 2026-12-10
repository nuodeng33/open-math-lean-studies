import MAISRealQuantifierElimination

/-!
Run from the Formal project with
`lake env lean --trust=0 ../MAIS-O45/verify_quantifier_elimination.lean`.
These examples check the semantics of the symbolic compiler at a
parameter boundary and under alternating quantifiers.
-/

open MAIS.RealQuantifierElimination MvPolynomial SignType

private noncomputable def squareImage : Formula (Fin 1) :=
  .exists_ (.atom (X none ^ 2 - X (some 0)) 0)

example (s : ℝ) : squareImage.eliminate.run (fun _ => s) = true ↔ 0 ≤ s := by
  rw [Formula.eliminate_correct]
  change (∃ y : ℝ, sign (aeval (fun i => Option.elim i y (fun _ => s))
    (X none ^ 2 - X (some 0) : MvPolynomial (Option (Fin 1)) ℚ)) = 0) ↔ _
  simp only [map_sub, map_pow, aeval_X, Option.elim_none, Option.elim_some, sign_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    linarith [sq_nonneg y]
  · intro hs
    exact ⟨Real.sqrt s, sub_eq_zero.mpr (Real.sq_sqrt hs)⟩

private noncomputable def nested : Formula (Fin 1) :=
  .forall_ (.exists_ (.atom (X none + X (some none) - X (some (some 0))) 0))

example (s : ℝ) : nested.eliminate.run (fun _ => s) = true := by
  rw [Formula.eliminate_correct]
  change ¬∃ y : ℝ, ¬∃ z : ℝ, sign (aeval
    (fun i => Option.elim i z (fun j => Option.elim j y (fun _ => s)))
    (X none + X (some none) - X (some (some 0)) : MvPolynomial (Option (Option (Fin 1))) ℚ)) = 0
  simp only [map_sub, map_add, aeval_X, Option.elim_none, Option.elim_some, sign_eq_zero_iff]
  rintro ⟨y, h⟩
  exact h ⟨s - y, by ring⟩
