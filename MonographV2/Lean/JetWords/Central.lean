import JetWords.Six
import SixCentralBoxChecks
namespace JetWords.Six
open Polynomial MultiplicationBudget ChapterSixVolume
noncomputable section

def Central (b : Fin 6) : Prop :=
  ∀ (a : Fin 33 → ℝ) (c γ : ℝ),
    γ^2 = 1 → a 32 = 1 → a 31 = 0 → a 30 = 0 → a 29 = 1 →
    (∀ j : Fin 26, j.val ≠ 3 → |sixTau00TargetExterior a c j| ≤ (sixCentralH b j : ℝ)) →
      sixCentralContains b (sixTau00TargetExterior a c 3) →
      Computes (MultiplicationBudget.inputs ℝ) 6 (decodeSlots ((Polynomial.X:P)^2 + C c) (C γ*Polynomial.X) a)

theorem central_range : fits 38 sixTauOps = true := by decide +kernel

theorem make_central (b : Fin 6) (z : SixBoxAffine) (xs : Array Input)
    (hc : SixCentralBoxChecks z b) (hm : Calibrated 720 z xs)
    (ha : accepts ⟨38,720⟩ xs sixTauOps sixTauEnds (table z) = true) :
    Central b := by
  have rows := row_proof hm sixTau_topological central_range (by decide +kernel) ha
  intro a c γ hg h32 h31 h30 h29 ht hq
  exact sixCentral_checked_chart z b hc a c γ hg h32 h31 h30 h29 ht hq rows

theorem central_cover (charts : ∀ i : Fin 6, Central i) (x : Fin 31 → ℝ)
    (hg : sixCenteredInput x 29 ≠ 0)
    (hdom : sixSourceMax x = |sixCenteredInput x 29|^(2/3:ℝ)) :
    Computes (MultiplicationBudget.inputs ℝ) 6 (centeredPoly 32 x) :=
  sixSource_gamma_all_charts charts x hg hdom

#print axioms make_central
#print axioms central_cover
end
end JetWords.Six
