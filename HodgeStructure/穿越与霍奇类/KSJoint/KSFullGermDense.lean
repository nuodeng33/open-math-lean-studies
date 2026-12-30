import KSFullGermRegular

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

theorem nearEqual (i : I) (g : V → ℂ) (x : V)
    (h : ContinuousAt g x) (p : ∀ᶠ y in 𝓝 x, y i ≠ 0 → g y = 0) : g x = 0 := by
  by_cases a : x i = 0
  · have e := h.tendsto.comp (varyLimit i x)
    apply tendsto_nhds_unique_of_eventuallyEq e tendsto_const_nhds
    filter_upwards [(varyLimit i x).eventually p,varyOften i x a] with t h k using h k
  exact p.self_of_nhds a

theorem complexLinear (f : V → ℂ) (x : V) (h : DifferentiableAt ℂ f x)
    (z : ℂ) (v : V) :
    fderiv ℝ f x (z • v) = z • fderiv ℝ f x v := by
  rw [h.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ f x) _ _

theorem extend (i : I) (f : V → ℂ) (x : V)
    (e : ContDiffAt ℝ ∞ f x) (d : ∀ᶠ y in 𝓝 x, y i ≠ 0 → DifferentiableAt ℂ f y) :
    DifferentiableAt ℂ f x := by
  let u := fderiv ℝ f x
  have m (z : ℂ) (v : V) : u (z • v) = z • u v := by
    have c : ContinuousAt (fderiv ℝ f) x := (e.fderiv_right (m:=0) (by simp)).continuousAt
    have first : ContinuousAt (fun y => fderiv ℝ f y (z • v)) x :=
      c.clm_apply (continuousAt_const (y:=z • v))
    have later : ContinuousAt (fun y => fderiv ℝ f y v) x :=
      c.clm_apply (continuousAt_const (y:=v))
    have final : ContinuousAt (fun y => z * fderiv ℝ f y v) x := continuousAt_const.mul later
    refine sub_eq_zero.mp (nearEqual i
      (fun y => fderiv ℝ f y (z • v)-z * fderiv ℝ f y v) x (first.sub final) ?_)
    filter_upwards [d] with y hy b using sub_eq_zero.mpr (complexLinear f y (hy b) z v)
  let w : V →L[ℂ] ℂ := {
    toFun := u
    map_add' := map_add u
    map_smul' := m
    cont := u.continuous }
  exact (differentiableAt_iff_restrictScalars (𝕜':=ℂ) ℝ (e.differentiableAt (by simp))).mpr ⟨w,rfl⟩

theorem regular (i : I) {f g : V → ℂ} (pf : good f)
    (pg : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x) (h : ∀ᶠ x in 𝓝 0, x i * g x = f x) :
    good g := by
  filter_upwards [pg,((pf.and h).eventually_nhds)] with x e k
  refine ⟨e,extend i g x e ?_⟩
  filter_upwards [k.eventually_nhds] with y m b
  have k : axis i y ≠ 0 := b
  have u := (m.self_of_nhds.1.2.mul ((axis i).differentiable.differentiableAt.inv k))
  apply u.congr_of_eventuallyEq
  filter_upwards [m,(axis i).continuous.continuousAt.eventually_ne k] with t r kt
  change g t = f t * (axis i t)⁻¹
  rw [←div_eq_mul_inv]
  exact (eq_div_iff kt).mpr ((mul_comm _ _).trans r.2)

theorem cancel (i : I) {f : V → ℂ} (a : good f)
    (h : ∀ᶠ x in 𝓝 0, x i * f x = 0) : f =ᶠ[𝓝 0] (fun _ => 0) := by
  filter_upwards [a,h.eventually_nhds] with x e p
  exact nearEqual i f x e.2.continuousAt (p.mono fun _ hy q => (mul_eq_zero.mp hy).resolve_left q)

end
end KSGerm