module

public import MAISO2Diameter
public import MAISO2Anchors
public import MAISO2DAGRates
public import MAISO2SmallBudget

@[expose] public section

/-! Entrypoint in the order of Xu, Minimax recovery of causal models
from sampled behavior (11 December 2026). We also give a single statement
of Theorem 3 in terms of the extended-natural sample count. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

open scoped ENat

theorem sample_of_least {ε ζ : ℝ} {n : ℕ}
    (h : IsLeast {m : ℕ | R (experiment (interval B) guess δ) ζ m ≤ ε} n) :
    sampleCount B ε δ ζ = n := by
  apply le_antisymm
  · exact sInf_le ⟨n,h.1,rfl⟩
  · apply le_sInf
    rintro _ ⟨m,hm,rfl⟩
    exact_mod_cast (show n ≤ m from h.2 hm)

theorem theorem3 (hb : 0 < B) (hu : B < 1) (hd : 0 < δ) :
    let f := F (interval B) guess δ
    let Z := Ico (0:ℝ) (1/2)
    f = width B δ / 4 ∧
    (δ < B/(B+2) →
      (∀ ζ ∈ Z, sampleCount B f δ ζ = ⊤) ∧
      ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Ioc (0:ℝ) g, ∀ ζ ∈ Z, ∃ n : ℕ,
        sampleCount B (f+γ) δ ζ = n ∧ c*Real.log (1/γ)/(1-2*ζ)^2 ≤ (n:ℝ) ∧
          (n:ℝ) ≤ C*Real.log (1/γ)/(1-2*ζ)^2) ∧
    (B/(B+2) ≤ δ → δ < B/2 →
      ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ γ ∈ Icc (0:ℝ) g, ∀ ζ ∈ Z, ∃ n : ℕ,
        sampleCount B (f+γ) δ ζ = n ∧ c/(1-2*ζ)^2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C/(1-2*ζ)^2) ∧
    (B/2 ≤ δ → ∀ ζ ∈ Z, sampleCount B f δ ζ = 0) := by
  refine ⟨floor_eq hb hu.le hd.le,?_,?_,?_⟩
  · intro hl
    obtain ⟨htop,g,c,C,hg,hc,hC,h⟩ := phase_small hb hu hd hl
    refine ⟨fun ζ hz => (htop ζ hz).1,g,c,C,hg,hc,hC,?_⟩
    intro γ hγ ζ hz
    obtain ⟨n,hn,h'⟩ := h γ hγ ζ hz
    exact ⟨n,sample_of_least hn,h'⟩
  · intro hl hr
    obtain ⟨g,c,C,hg,hc,hC,h⟩ := phase_middle hb hu hl hr
    refine ⟨g,c,C,hg,hc,hC,?_⟩
    intro γ hγ ζ hz
    obtain ⟨n,hn,h'⟩ := h γ hγ ζ hz
    exact ⟨n,sample_of_least hn,h'⟩
  · exact fun hl _ hz => (phase_large hb hu hl hz).2.2

-- §1, §2. Eq. (1) is the definition Sparse.r.
#print axioms IndependentCPT.normalized_DAG
#print axioms MAIS.O2.Radius.mixture_norm
#print axioms MAIS.O2.Radius.eq1_lipschitz
#print axioms MAIS.O2.Sparse.duality
#print axioms MAIS.O2.Sparse.theorem1
#print axioms MAIS.O2.Sparse.rational_lub
#print axioms MAIS.O2.Sparse.common_iff
#print axioms MAIS.O2.Radius.ambient
#print axioms MAIS.O2.Radius.thin
#print axioms MAIS.O2.Radius.compatible_iff
#print axioms MAIS.O2.Radius.theorem2
#print axioms MAIS.O2.Radius.binary_minimax
#print axioms IndependentAdaptive.exactly
#print axioms IndependentAdaptive.endpoint
#print axioms MAIS.O2.Example.diameter_counterexample
#print axioms MAIS.O2.Example.identification_modulus

-- §§3 and 4.
#print axioms MAIS.O2.Radius.original_rates
#print axioms IndependentCPT.profile_mesh
#print axioms IndependentCPT.original_grid
#print axioms IndependentCPT.zero_right

-- §5, including Eq. (3) and the exact 31-query example.
#print axioms equation3
#print axioms phase_limit
#print axioms phase_small
#print axioms phase_middle
#print axioms phase_large
#print axioms theorem3
#print axioms thirtyOne

end
end MAIS.O2.Scalar
