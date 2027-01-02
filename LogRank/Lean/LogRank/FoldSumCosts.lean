module

public import LogRank.FoldSumAlphabet
public import LogRank.DriftRoute

/-! Alphabet mass and weighted squared energy count each shared coordinate exactly once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Matrix Jet Grade
open scoped Classical

open Compression

namespace Amalgam

variable {X Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {G : ℕ}
    {u : V → ℕ} {v : I → ℕ}

def chart (f : Z ↪ I) (p : X → V → ℝ) (q : X → I → ℝ) (x : X) :=
  combine f (p x) (q x)

omit [Fintype V] [Fintype I] [Fintype Z] in
theorem range (f : Z ↪ I) (hu : RangeOK u G) (hv : RangeOK v G) :
    RangeOK (combine f u v) G := by
  rintro (a|b)
  · exact hu a
  exact hv b.val

theorem mass_exact (f : Z ↪ I) (p : X → V → ℝ) (q : X → I → ℝ)
    (u : V → ℕ) (v : I → ℕ) (B c : ℕ) :
    (∑ a, letterMass B c (combine f u v) (chart f p q) a) +
      (∑ a, letterMass B c v q (f a)) =
      (∑ a, letterMass B c u p a) + (∑ a, letterMass B c v q a) := by
  have he : letterMass B c (combine f u v) (chart f p q) =
      combine f (letterMass B c u p) (letterMass B c v q) := by
    funext a
    cases a <;> rfl
  rw [he]
  exact sum_combine f _ _

theorem bill_exact (f : Z ↪ I) (p : V → ℝ) (q : I → ℝ)
    (u : V → ℕ) (v : I → ℕ) (b G : ℕ) :
    en (WeightToll.bill b G (combine f u v) (combine f p q)) +
      en (WeightToll.bill b G (v ∘ f) (q ∘ f)) =
      en (WeightToll.bill b G u p) + en (WeightToll.bill b G v q) := by
  rw [en_sum,en_sum,en_sum,en_sum]
  have he : (fun a => WeightToll.bill b G (combine f u v) (combine f p q) a ^ 2) =
      combine f (fun a => WeightToll.bill b G u p a ^ 2)
        (fun a => WeightToll.bill b G v q a ^ 2) := by
    funext a
    cases a <;> rfl
  rw [he]
  exact sum_combine f _ _

end Amalgam

end LogRank.Fold
