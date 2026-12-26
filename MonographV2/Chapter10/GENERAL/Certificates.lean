import FixedComponent
import SignCompetition.Margins

open Set Filter Topology Polynomial SignBudget SignBudget.Concrete
namespace MF01.General
noncomputable section
set_option autoImplicit false

/-- The sign-profile compiler is the very same original padded graph used
by the three-certificate paper: not just a feasible polynomial family. -/
theorem rawPoly_eq_original_program (m : ℕ) (z : RawWeights m) :
    rawPoly m z = SignCompetition.program m z := rfl

/-- GENERAL §8, using the exact certified first threshold of the original
three preparation routes, and (1) in the prescribed original component. -/
theorem certificate_one_prescribed_component {M k : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M))
    (hinf : ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap M θ)) '' connectedComponentIn (robustLocus (rawMap M)) x)
        = E M δ.val)
    (hk : 6+8*k ≤ M) :
    ∃ a ∈ Ioo (0 : ℝ) 1, (∀ δ, SignCompetition.Routes.Certified M k δ ↔ a ≤ δ) ∧
      E M a < accuracy k ∧
      ∃ θ ∈ connectedComponentIn (robustLocus (rawMap M)) x,
      ∃ ε < accuracy k,
      ∀ δ : ℝ, a ≤ δ → Fits (SignCompetition.program M θ) δ ε := by
  obtain ⟨a,ha,hcert,hmarg⟩ := SignCompetition.Routes.first_gap hk
  obtain ⟨θ,hθ,ε,hε,hfit⟩ := component_strict_all_larger hx hinf ⟨a,ha.1,ha.2⟩ hmarg
  exact ⟨a,ha,hcert,hmarg,θ,hθ,ε,hε,fun δ hd => by
    rw [←rawPoly_eq_original_program]
    exact hfit δ hd⟩

/-- The entire choice indexed by the affordable tail index is fixed
inside *one and the same prescribed component* before observing a gap.
No continuity or attainment claim is made by the choice. -/
theorem certificate_family_prescribed_component {M : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M))
    (hinf : ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap M θ)) '' connectedComponentIn (robustLocus (rawMap M)) x)
        = E M δ.val) :
    ∃ z : ℕ → SignCompetition.Params M,
    ∀ k : ℕ, 6+8*k ≤ M →
      z k ∈ connectedComponentIn (robustLocus (rawMap M)) x ∧
      ∃ ε < accuracy k, ∀ δ : ℝ, SignCompetition.Routes.Certified M k δ →
        Fits (SignCompetition.program M (z k)) δ ε := by
  classical
  have aux (k : ℕ) : ∃ θ : SignCompetition.Params M, 6+8*k ≤ M →
      θ ∈ connectedComponentIn (robustLocus (rawMap M)) x ∧
      ∃ ε < accuracy k, ∀ δ : ℝ, SignCompetition.Routes.Certified M k δ →
        Fits (SignCompetition.program M θ) δ ε := by
    by_cases hk : 6+8*k ≤ M
    · obtain ⟨a,_,hc,_,θ,hθ,ε,hε,hfit⟩ := certificate_one_prescribed_component hx hinf hk
      exact ⟨θ,fun _ => ⟨hθ,ε,hε,fun δ hδ => hfit δ ((hc δ).mp hδ)⟩⟩
    · exact ⟨x,fun hf => False.elim (hk hf)⟩
  choose z hz using aux
  exact ⟨z,hz⟩

/-- The original floor rule spends the saved setup cost on as many
tail blocks as fit; the chosen weights are fixed by the index in a
single previously selected robust component. -/
theorem indexed_prescribed_component {M : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M))
    (hinf : ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap M θ)) '' connectedComponentIn (robustLocus (rawMap M)) x)
        = E M δ.val) :
    ∃ z : ℕ → SignCompetition.Params M,
    (∀ k, 6+8*k ≤ M → z k ∈ connectedComponentIn (robustLocus (rawMap M)) x ∧
      ∃ ε < accuracy k, ∀ δ : ℝ, SignCompetition.Routes.Certified M k δ →
        Fits (SignCompetition.program M (z k)) δ ε) ∧
    ∀ (n L : ℕ) (δ : ℝ),
      ((2:ℝ)^L)⁻¹ ≤ δ → 5/32 ≤ (5/2)^n*δ → bestCost n L ≤ M →
      let k := (M-bestCost n L)/8
      z k ∈ connectedComponentIn (robustLocus (rawMap M)) x ∧
      ∃ ε < accuracy k, Fits (SignCompetition.program M (z k)) δ ε := by
  obtain ⟨z,hz⟩ := certificate_family_prescribed_component hx hinf
  refine ⟨z,hz,fun n L δ hd hn hm => ?_⟩
  let k := (M-bestCost n L)/8
  have hb := SignCompetition.Routes.bestCost_lower n L
  have hk : 6+8*k ≤ M := by dsimp [k]; omega
  obtain ⟨hmem,ε,hε,hf⟩ := hz k hk
  exact ⟨hmem,ε,hε,hf δ (SignCompetition.Routes.certified_best hd hn hm)⟩

/-- The identity is a continuous surjective presentation. Thus a loss
in a fixed robust component cannot survive *every* such presentation.
The quantification allows every component in each presentation to
exhibit some gap of strict loss. This is negated already by identity. -/
theorem identity_rules_out_universal_fixed_component_loss {M : ℕ} {x : RawWeights M}
    (hx : x ∈ robustLocus (rawMap M))
    (hinf : ∀ δ : Gap,
      sInf ((fun θ => profile δ (rawMap M θ)) '' connectedComponentIn (robustLocus (rawMap M)) x)
        = E M δ.val) :
    ¬ ∀ q : RawWeights M → RawWeights M, Continuous q → Function.Surjective q →
      ∀ y ∈ robustLocus (rawMap M ∘ q),
      ∃ δ : Gap, E M δ.val <
        sInf ((fun θ => profile δ (rawMap M (q θ))) '' connectedComponentIn (robustLocus (rawMap M ∘ q)) y) := by
  intro h
  obtain ⟨δ,hd⟩ := h id continuous_id Function.surjective_id x (by simpa using hx)
  simp only [Function.comp_id, id_eq, hinf δ, lt_self_iff_false] at hd

end
end MF01.General
