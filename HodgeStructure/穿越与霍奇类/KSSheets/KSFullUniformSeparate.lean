import KSFullUniformCell

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

open KSSeed (Pair Period chartNear quotient displacement)

theorem isolated (p : Pair) :
    ∀ᶠ t in 𝓝 p, ∀ n, displacement n = t → p = t := by
  by_cases h : quotient p = 0
  · have a := (chartNear p).self_of_nhds
    filter_upwards [chartNear p] with t r n m
    have v : quotient t = quotient p := by rw [←m,KSSeed.projectDisplacement,h]
    rw [v] at r
    exact add_right_cancel (a.symm.trans r)
  have b : ∀ᶠ t in 𝓝 p, quotient t ≠ 0 :=
    KSSeed.analyticQuotient.continuous.continuousAt.eventually (isOpen_ne.eventually_mem h)
  filter_upwards [b] with t q n m
  exact (q (by rw [←m,KSSeed.projectDisplacement])).elim

abbrev Gaussian := ℤ × ℤ
def complex (a : Gaussian) : ℂ := a.1 + a.2 * Complex.I

theorem single (p : ℂ) :
    ∀ᶠ t in 𝓝 p, ∀ n, complex n = t → p=t := by
  let F := fun t : ℂ => (t,(0:ℂ))
  have h : Continuous F := continuous_id.prodMk continuous_const
  filter_upwards [h.continuousAt.eventually (isolated (F p))] with t u n e
  exact congrArg Prod.fst (u (n,0) (Prod.ext e (by simp [displacement,F])))

theorem shifted (p : V) (i : I) :
    ∀ᶠ z in 𝓝 (0:V), ∀ n, p i ≠ complex n → z i + p i ≠ complex n := by
  have h : Continuous (fun z : V => z i + p i) := (continuous_apply i).add continuous_const
  have r : Tendsto (fun z : V => z i + p i) (𝓝 0) (𝓝 (p i)) := by
    simpa using (h.continuousAt (x:=0)).tendsto
  filter_upwards [r.eventually (single (p i))] with z u n k e
  exact k ((u n e.symm).trans e)

end
end KSUniform