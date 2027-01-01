import SwCorrect

namespace ScaleWords

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {P Q F : Submodule K A} {x y z : A} {n : ℕ}

theorem stage [CharZero K] (r : ∀ i ≤ n, Correct P i) : Advances P n := by
  intro z q u p
  change z ∈ (powers P (n+1)).comap (LinearMap.mulRight K u)
  apply Submodule.mem_span.mp q
  rintro t ⟨y,h,i,l,rfl⟩
  exact powers_mono P (Nat.add_le_add_right l 1) (pivot (r i l) h p)

theorem correct [CharZero K] (d : Lie P) (n : ℕ) : Correct P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact start_correct P
    | succ n =>
      have k : ∀ i ≤ n, Correct P i := fun i hi => ih i (by omega)
      exact grow d (k _ le_rfl) (stage k)

theorem advance [CharZero K] (d : Lie P) (n : ℕ) : Advances P n :=
  stage (fun i _ => correct d i)

end ScaleWords
