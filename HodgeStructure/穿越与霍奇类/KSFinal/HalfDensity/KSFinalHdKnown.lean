import KSFinalHdRecovery

namespace KSFinal
namespace HalfDensity

open Finset

open Module

/-- The observed powers are h(t), h(d+t), ..., where d is the block
length and t the tail. Triangular inversion avoids rational division. -/
def powers (c : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ range (m+1), m.choose j * 2^j * c (m-j)

def inverse (h : ℕ → ℕ) (m : ℕ) : ℕ :=
  h m - ∑ j ∈ (range m).attach,
    m.choose (j.val+1) * 2^(j.val+1) * inverse h (m-(j.val+1))
termination_by m
decreasing_by
  have := mem_range.mp j.property
  omega

theorem inversion (c : ℕ → ℕ) (m : ℕ) : inverse (powers c) m = c m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [inverse]
    have f : (∑ j ∈ (range m).attach,
        m.choose (j.val+1) * 2^(j.val+1) * inverse (powers c) (m-(j.val+1))) =
        ∑ j ∈ range m, m.choose (j+1) * 2^(j+1) * c (m-(j+1)) := by
      rw [← sum_attach (range m) (fun j =>
        m.choose (j+1) * 2^(j+1) * c (m-(j+1)))]
      apply sum_congr rfl
      intro j _
      rw [ih _ (by have := mem_range.mp j.property; omega)]
    rw [f,powers,sum_range_succ']
    simp

def multiplicities (c : ℕ → ℕ) (r : ℕ) (j : Fin (r+1)) : ℕ :=
  r.choose j * c (r-j)

def threshold (h : ℕ → ℕ) (r : ℕ) : ℕ :=
  lost Fin.val (multiplicities (inverse h) r)

theorem usable (c : ℕ → ℕ) (r : ℕ) :
    threshold (powers c) r = lost Fin.val (multiplicities c r) := by
  have e : inverse (powers c) = c := funext (inversion c)
  rw [threshold,e]

theorem power_size (c : ℕ → ℕ) (r : ℕ) :
    finrank ℚ (Tiles Fin.val (multiplicities c r)) = powers c r := by
  rw [total_size,powers,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold multiplicities
  ring

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℚ E] [Module ℚ F]
    [FiniteDimensional ℚ E]

theorem recovery_from_counts (c : ℕ → ℕ) (r : ℕ)
    (U V : Subspace ℚ E) (e : F) (C : E → E → F)
    (sz : finrank ℚ E = powers c r)
    (g : Measured e C Fin.val (multiplicities c r))
    (h : powers c r + threshold (powers c) r < finrank ℚ U + finrank ℚ V) :
    Submodule.span ℚ (supplied U V e C) = ⊤ := by
  apply recover U V e C g
  rw [usable] at h
  omega

end HalfDensity
end KSFinal
