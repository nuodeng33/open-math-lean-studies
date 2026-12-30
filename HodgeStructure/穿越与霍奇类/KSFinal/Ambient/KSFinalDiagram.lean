import KSFinalTable

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9)
include hf hn hd

/-- An explicit recovery polynomial for the unique optimum. -/
def reversing (K : Type*) [Field K] : Polynomial K :=
  Polynomial.C ((3440640:K)⁻¹) * (Polynomial.X + Polynomial.C 14) *
    (Polynomial.X + Polynomial.C 6) * (Polynomial.X - Polynomial.C 2) *
    (Polynomial.X - Polynomial.C 10)

theorem signed_formula (j : I) : solves F C hc j (-1) (reversing K) := by
  rw [mode_criterion F C hc hf hn hd, interpolation]
  norm_num [rootsFor,evenRoots,reversing]

/-- Complete finite-exception description, also over arbitrary non-ordered
    characteristic zero fields. The cost five count occurs at the excluded
    weight +1, where one root coincides with the desired signal. -/
theorem phase_diagram (j : I) (a : K) :
    let P := (eraseAxis F j).proj (tr K N)
    let Ω := weighted F C j a
    ((∃ p, solves F C hc j a p) ↔
      ¬ (a = -15 ∨ a = -13 ∨ a = -11 ∨ a = -9 ∨ a = 1)) ∧
    ((∃ p, solves F C hc j a p) →
      (∀ q ∈ exceptional, a = (q:K) → exactCost C hc P Ω (bill q)) ∧
      ((∀ q ∈ exceptional, a ≠ (q:K)) → exactCost C hc P Ω 8)) := by
  classical
  have h := weight_law F C hc hf hn hd j a
  refine ⟨h.1,?_⟩
  intro he
  have hv := h.2 he
  constructor
  · intro q hq heq
    subst a
    rw [special_count q hq] at hv
    exact hv
  · intro hg
    rw [generic_count a hg] at hv
    exact hv

end Forms
end
end KSFinal
