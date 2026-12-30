import KSFullGradedAll

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

/-- A scalar has the specified real smoothness and is complex
differentiable throughout some neighbourhood. -/
def germ (p : V) (f : V → ℂ) := ∀ᶠ z in 𝓝 p, goodAt f z

variable {f g : V → ℂ}
theorem ofNice (h : nice f) (p : V) : germ p f :=
  Eventually.of_forall fun z => ⟨h.1.contDiffAt,h.2 z⟩

theorem scalar (a : ℂ) : germ p (fun _ => a) :=
  ofNice (nice.fromHol contDiff_const) p

theorem germ.add (h : germ p f) (k : germ p g) : germ p (f+g) := by
  filter_upwards [h,k] with z u v
  exact ⟨u.1.add v.1,u.2.add v.2⟩

theorem germ.neg (h : germ p f) : germ p (-f) := by
  filter_upwards [h] with z u
  exact ⟨u.1.neg,u.2.neg⟩

theorem germ.mul (h : germ p f) (k : germ p g) : germ p (f*g) := by
  filter_upwards [h,k] with z u v
  exact ⟨u.1.mul v.1,u.2.mul v.2⟩

theorem germ.congr (h : germ p f) (e : f =ᶠ[𝓝 p] g) : germ p g := by
  filter_upwards [h,eventually_eventually_nhds.mpr e] with z u v
  exact ⟨u.1.congr_of_eventuallyEq (EventuallyEq.symm v),u.2.congr_of_eventuallyEq (EventuallyEq.symm v)⟩

theorem germ.pre {ρ : V → V} (r : ContDiff ℂ ω ρ) (h : germ (ρ p) f) : germ p (f ∘ ρ) := by
  filter_upwards [r.continuous.continuousAt.eventually h] with z u
  exact ⟨u.1.comp z ((r.of_le (by simp)).restrict_scalars ℝ).contDiffAt,
    u.2.comp z (r.differentiable (by simp) z)⟩

end
end KSRegular