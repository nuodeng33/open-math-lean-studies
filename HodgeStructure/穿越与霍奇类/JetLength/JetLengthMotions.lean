import JetLengthShift

namespace JetLength

variable {K B I J : Type} [Field K] [DecidableEq I]

def row (v : J → B → I → K) : List J → Faces B I K
  | [] => vacuum
  | j::js => step (v j) (row v js)

def profile (v : J → B → I → K) :=
  Submodule.span K (Set.range (row v))

theorem row_pure (v : J → B → I → K) (w : List J) :
    Pure w.length (row v w) := by
  induction w with
  | nil =>
    intro b S h
    simp only [List.length_nil] at h
    simp [row,vacuum,h]
  | cons j js ih => exact step_pure ih _

theorem row_single (v : J → B → I → K) (j : J) (b : B) (i : I) :
    row v [j] b {i} = v j b i := by
  simp [row,step,vacuum]

variable {Q : Type} [AddCommGroup Q] [Module K Q]

/-- Only the first homogeneous action is prescribed. Higher terms may vary. -/
structure Model (v : J → B → I → K) (Q : Type) [AddCommGroup Q] [Module K Q] where
  read : Q →ₗ[K] Faces B I K
  start : Q
  move : J → Q → Q
  at_start : read start = vacuum
  advance : ∀ j x d, Starts d (read x) → Starts (d+1) (read (move j x))
  principal : ∀ j x d, Starts d (read x) →
    part (d+1) (read (move j x)) = step (v j) (part d (read x))

def word {v : J → B → I → K} (M : Model v Q) : List J → Q
  | [] => M.start
  | j::js => M.move j (word M js)

end JetLength
