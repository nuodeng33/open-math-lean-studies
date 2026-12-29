module

public import RankCompetition.TR05.JetLimit

/-!
A common transverse analytic change does not affect the limiting coefficient vector.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

variable {q : ℕ} {α : Fin q → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def value (x : Fin q → E) (z : ℝ) := ∑ i, z^i.val • x i

/-- Move the evaluation nodes and the transverse parameter at the same rate. -/
theorem recover_limit (h : Function.Injective α) (F : ℝ × ℝ → E)
    (hf : AnalyticAt ℝ F 0) (x : Fin q → E)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), F (z,0) = value x z) :
    Tendsto (fun s => recover α (fun j => F (s * α j,s)) s) (𝓝[≠] 0) (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hw := stable h hf (1,0) (0,1) (0,0) i
  have e₁ (s : ℝ) (j : Fin q) :
      s • (α j • ((1,0) : ℝ × ℝ) + (0,1)) = (s * α j,s) := by
    ext <;> simp
  have e₂ (s : ℝ) (j : Fin q) :
      s • (α j • ((1,0) : ℝ × ℝ) + (0,0)) = (s * α j,0) := by
    ext <;> simp
  simp only [e₁,e₂,smul_sub] at hw
  have h₀ : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hall : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ j, F (s * α j,0) = value x (s * α j) := by
    apply eventually_all.mpr
    intro j
    have hs : Tendsto (fun s : ℝ => s * α j) (𝓝[≠] 0) (𝓝 0) := by
      simpa using h₀.mul_const (α j)
    exact hs.eventually he
  have H := hw.add_const (x i)
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [hall,self_mem_nhdsWithin] with s hu hs
  have he' : (fun j => F (s * α j,0)) = samples α x s := funext hu
  have hz := congrFun (recover_sample h x (show s ≠ 0 from hs)) i
  rw [← he'] at hz
  change recover α (fun j => F (s * α j,s)) s i -
    recover α (fun j => F (s * α j,0)) s i + x i = _
  rw [hz,sub_add_cancel]

end RankCompetition.TR05.Jet
