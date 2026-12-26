import GeneralRawFinal
import Certificates
import StrictBudget
open Set Filter Topology Polynomial SignBudget SignBudget.Concrete
namespace MF01.General
noncomputable section
set_option autoImplicit false

/-- Original GENERAL (1) in the prescribed actual raw robust component:
the previously separate consumer hypothesis is completely discharged. -/
theorem robust_component_infimum {M : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M)) :
    ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap M θ)) '' connectedComponentIn (robustLocus (rawMap M)) x)
        = E M δ.val := by
  obtain ⟨G,hopen,hpath,hsub,happrox,hinf⟩ :=
    GENERAL_raw_component M (Or.inl rfl) hx
  exact hinf

/-- Full original GENERAL §8: any prescribed raw robust component,
actual first threshold and strict fixed margin for all certified gaps. -/
theorem GENERAL_certificate_one {M k : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M)) (hk : 6+8*k ≤ M) :
    ∃ a ∈ Ioo (0 : ℝ) 1, (∀ δ, SignCompetition.Routes.Certified M k δ ↔ a ≤ δ) ∧
      E M a < accuracy k ∧
      ∃ θ ∈ connectedComponentIn (robustLocus (rawMap M)) x,
      ∃ ε < accuracy k,
      ∀ δ : ℝ, a ≤ δ → Fits (SignCompetition.program M θ) δ ε :=
  certificate_one_prescribed_component hx (robust_component_infimum hx) hk

/-- Every affordable tail k is handled in this single component, with the
index-specific actual weights and margin both fixed before the gap. -/
theorem GENERAL_certificate_family {M : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M)) :
    ∃ z : ℕ → SignCompetition.Params M,
    ∀ k : ℕ, 6+8*k ≤ M →
      z k ∈ connectedComponentIn (robustLocus (rawMap M)) x ∧
      ∃ ε < accuracy k, ∀ δ : ℝ, SignCompetition.Routes.Certified M k δ →
        Fits (SignCompetition.program M (z k)) δ ε :=
  certificate_family_prescribed_component hx (robust_component_infimum hx)

/-- The exact original variable-precision floor rule, including the
uniform bound for all certified gaps at every affordable index. -/
theorem GENERAL_indexed_component {M : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M)) :
    ∃ z : ℕ → SignCompetition.Params M,
    (∀ k, 6+8*k ≤ M → z k ∈ connectedComponentIn (robustLocus (rawMap M)) x ∧
      ∃ ε < accuracy k, ∀ δ : ℝ, SignCompetition.Routes.Certified M k δ →
        Fits (SignCompetition.program M (z k)) δ ε) ∧
    ∀ (n L : ℕ) (δ : ℝ),
      ((2:ℝ)^L)⁻¹ ≤ δ → 5/32 ≤ (5/2)^n*δ → bestCost n L ≤ M →
      let k := (M-bestCost n L)/8
      z k ∈ connectedComponentIn (robustLocus (rawMap M)) x ∧
      ∃ ε < accuracy k, Fits (SignCompetition.program M (z k)) δ ε :=
  indexed_prescribed_component hx (robust_component_infimum hx)

/-- Identity continuous surjective presentation already defeats a
purported strict loss in every robust component of every presentation. -/
theorem GENERAL_no_universal_fixed_component_loss {M : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M)) :
    ¬ ∀ q : RawWeights M → RawWeights M, Continuous q → Function.Surjective q →
      ∀ y ∈ robustLocus (rawMap M ∘ q),
      ∃ δ : Gap, E M δ.val <
        sInf ((fun θ => profile δ (rawMap M (q θ))) '' connectedComponentIn (robustLocus (rawMap M ∘ q)) y) :=
  identity_rules_out_universal_fixed_component_loss hx (robust_component_infimum hx)

/-- Exact equality of all strict feasible budget sets if one component is
prescribed independently at each budget. -/
theorem GENERAL_strict_budget_sets
    (x : ∀ m : ℕ, RawWeights m)
    (hx : ∀ m, x m ∈ robustLocus (rawMap m))
    (a : Gap) (b : ℝ) :
    {m : ℕ | ∃ θ ∈ connectedComponentIn (robustLocus (rawMap m)) (x m),
         ∃ ε < b, Fits (rawPoly m θ) a.val ε} =
    {m : ℕ | ∃ p : Poly, Feasible m p ∧ ∃ ε < b, Fits p a.val ε} :=
  strict_budget_sets_preserved x hx (fun m => robust_component_infimum (hx m)) a b

#print axioms robust_component_infimum
#print axioms GENERAL_certificate_one
#print axioms GENERAL_certificate_family
#print axioms GENERAL_indexed_component
#print axioms GENERAL_no_universal_fixed_component_loss
#print axioms GENERAL_strict_budget_sets
end
end MF01.General
