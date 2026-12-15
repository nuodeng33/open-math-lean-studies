/-
FR-03 (OpenProblemsInNLA): formal definitions of the Paley frame Φ_p.
Rows are labelled by `Option (QR p)` (`none` = the row 0, `some r` = r ∈ Q),
columns by `Option (ZMod p)` (`none` = the column ∞, `some j` = j ∈ {0,…,p-1}).
-/
import Mathlib

open Complex Finset
open scoped ComplexConjugate

namespace PaleyFrame

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- The nonzero quadratic residues modulo p. -/
def QR : Type := {r : ZMod p // r ≠ 0 ∧ IsSquare r}

instance : Fintype (QR p) := by unfold QR; classical exact Subtype.fintype _
instance : DecidableEq (QR p) := by unfold QR; classical infer_instance

/-- The additive character j ↦ exp(2πi j / p). -/
abbrev ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar

/-- The Legendre symbol as a ℂ-valued multiplicative character (χ 0 = 0). -/
abbrev χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

/-- The Paley frame Φ_p:
Φ 0 j = p^{-1/2}, Φ r j = √(2/p) exp(-2πi r j/p), Φ 0 ∞ = 1, Φ r ∞ = 0. -/
def Φ : Matrix (Option (QR p)) (Option (ZMod p)) ℂ := fun i j =>
  match i, j with
  | none, none => 1
  | none, some _ => (((Real.sqrt p)⁻¹ : ℝ) : ℂ)
  | some _, none => 0
  | some r, some x => ((Real.sqrt (2 / p) : ℝ) : ℂ) * ψ p (-(r.1 * x))

/-- Hermitian inner product of two columns of Φ_p. -/
def colInner (x y : Option (ZMod p)) : ℂ := ∑ i, conj (Φ p i x) * Φ p i y

/-- The Gauss sum g = ∑ χ(t) e(t/p). -/
abbrev g : ℂ := gaussSum (χ p) (ψ p)

end

end PaleyFrame
