/-
The FR-03 problem statement.

Encoding of the condition number. For a matrix M with columns indexed by a nonempty finite type,
κ₂(M) ≤ C (with κ₂ = ∞ for dependent columns) holds iff there is a > 0 with
  a ‖v‖² ≤ ‖M v‖² ≤ C² a ‖v‖²   for all v
(take a = σ_min(M)²; conversely σ_min² ≥ a and σ_max² ≤ C² a). This is `CondLE M C`.
The equivalence itself is elementary linear algebra and is not machine-checked here
(see lean/README.md).
-/
import PaleyFrame.Basic

open Complex Finset

namespace PaleyFrame

/-- Squared Euclidean norm. -/
def sqNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- κ₂(M) ≤ C, in the form ∃ a > 0, a‖v‖² ≤ ‖Mv‖² ≤ C² a ‖v‖². -/
def CondLE {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (C : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ v : n → ℂ,
    a * sqNorm v ≤ sqNorm (M.mulVec v) ∧ sqNorm (M.mulVec v) ≤ C ^ 2 * a * sqNorm v

/-- The column submatrix (Φ_p)_S. -/
noncomputable def colSub (p : ℕ) [Fact p.Prime] (S : Finset (Option (ZMod p))) :
    Matrix (Option (QR p)) S ℂ := fun i j => Φ p i j.1

/-- **FR-03** (Randomstrasse 101, Conjecture 29, bounded-condition-number form). -/
def FR03 : Prop :=
  ∃ ε c C : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, p₀ ≤ p → p % 4 = 1 →
    ∀ S : Finset (Option (ZMod p)), 1 ≤ S.card →
      (S.card : ℝ) ≤ ⌊c * (p : ℝ) ^ (1 / 2 + ε)⌋ →
        haveI : Fact p.Prime := ⟨hp⟩
        CondLE (colSub p S) C

end PaleyFrame
