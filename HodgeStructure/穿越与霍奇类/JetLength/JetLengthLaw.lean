import JetLengthBlend

namespace JetLength

variable {K B I J : Type} [Field K] [DecidableEq I] {Q : Type} [Ring Q] [Algebra K Q] {v : J → B → I → K}

structure Law (v : J → B → I → K) (Q : Type) [Ring Q] [Algebra K Q] where
  read : Q →ₗ[K] Faces B I K
  labels : J → Q
  unital : read 1 = vacuum
  multiplicative : ∀ x y, read (x*y) = blend (read x) (read y)
  centered : ∀ j b, read (labels j) b ∅ = 0
  singleton : ∀ j b i, read (labels j) b {i} = v j b i

def asModel (law : Law v Q) : Model v Q where
  read := law.read
  start := 1
  move j x := law.labels j * x
  at_start := law.unital
  advance := by
    intro j x d hg b S hs
    rw [law.multiplicative,only_singletons _ _ _ (law.centered j)
      (law.singleton j) hg b S hs.le]
    exact step_starts hg _ b S hs
  principal := by
    intro j x d hg
    rw [law.multiplicative,← step_part]
    ext b S
    by_cases h : S.card = d+1
    · simp [part, h, only_singletons _ _ _ (law.centered j) (law.singleton j) hg b S h.le]
    simp [part,h]

theorem algebra_bound [Fintype I] [Fintype B] [FiniteDimensional K Q]
    (law : Law v Q) : Module.finrank K (profile v) ≤ Module.finrank K Q :=
  lower (asModel law)

end JetLength
