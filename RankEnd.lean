module

public import RankLimit
public import RankStrict

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Rank
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}

open Sparse
open scoped Sparse
variable {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

/-- Every fixed full-rank model with positive solo probability above a
positive threshold recovers to a vanishing tolerance. There is no extra
assumption on correlations, minimizers or the singular values of U. -/
theorem vanishing [NeZero m] (hr : RankAt V s) (hs : 0 < s)
    (ha : 0 < a) (hγ : 0 < γ) (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a))
    (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    {ι : Type*} {L : Filter ι} {p g : ι → ℝ} {w : ι → ℝ≥0}
    (hp : Tendsto p L (𝓝 0)) (hv : Tendsto (fun x => (w x:ℝ) / p x) L (𝓝 0))
    (hg : Tendsto (fun x => g x / p x) L (𝓝 0)) (hp' : ∀ᶠ x in L, 0 < p x)
    (hg' : ∀ᶠ x in L, 0 ≤ g x) :
    let A := budget π ν
    let B := fun x => inflated n A (p x) (w x) (g x)
    let ε := fun x => resolution m s a γ (γ*a) A (p x) (B x)
    Tendsto ε L (𝓝 0) ∧ ∀ᶠ x in L, ∀ U : Dict (Ambient n) m,
      objective (p x) (noisy (law V π ν) (w x)) U ≤
        objective (p x) (noisy (law V π ν) (w x)) V + g x → Recovers V U (ε x) := by
  intro A B ε
  obtain ⟨he,hε⟩ := scaling m n A s a γ (γ*a) hp hv hg
  have hA := pos_budget ha hγ hν hpos hsolo
  have hs' : Real.sqrt m * 0 < s/2 := by linarith
  have hh : 0 < (1-(1-s^2/2))/4 := by nlinarith [sq_pos_of_pos hs]
  refine ⟨hε,?_⟩
  filter_upwards [hp',hg',(he.const_mul (Real.sqrt m)).eventually (gt_mem_nhds hs'),
    he.eventually (gt_mem_nhds zero_lt_one),hε.eventually (gt_mem_nhds hh)]
    with x hx h₁ h₂ h₃ h₄
  intro U hu
  exact full_rank hr hs hx ha hν hpos hγ hsolo (mul_pos hγ ha)
    (mean_floor ha hγ hν hpos hsolo) hA h₁ (coherence hr hs) hu
    (le_of_lt h₂) h₃ h₄

#print axioms vanishing
end Rank
end Dictionary
