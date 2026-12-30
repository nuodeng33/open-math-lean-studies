import KSFullGermDense

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

open Set MeasureTheory

def stretch (i : I) (x : V) (t : ℝ) : V := clip i x+t • (x i • unitVector i)

theorem start (i : I) (x : V) : stretch i x 0 = clip i x := by simp [stretch]

theorem finish (i : I) (x : V) : stretch i x 1 = x := by
  rw [stretch,one_smul,clipEq,sub_add_cancel]

theorem origin (i : I) (t : ℝ) : stretch i 0 t = 0 := by simp [stretch]

theorem smoothPath (i : I) : ContDiff ℝ ∞ (stretch i).uncurry := by
  have p : ContDiff ℝ ∞ (clip i) := (clip i).contDiff.restrict_scalars ℝ
  unfold Function.uncurry stretch
  fun_prop

theorem derivativePath (i : I) (x : V) (t : ℝ) :
    HasDerivAt (stretch i x) (x i • unitVector i) t := by
  have p := ((hasDerivAt_id' t).smul_const (x i • unitVector i)).const_add (clip i x)
  rwa [one_smul] at p

def safe (i : I) (f : V → ℂ) (x : V) :=
  ∀ t ∈ uIcc (0:ℝ) 1, goodAt f (stretch i x t)

theorem small (i : I) {f : V → ℂ} (h : good f) : ∀ᶠ x in 𝓝 0, safe i f x := by
  apply isCompact_uIcc.eventually_forall_of_forall_eventually
    (P:=fun x t => goodAt f (stretch i x t))
  intro t _
  have k : Tendsto (stretch i).uncurry (𝓝 (0,t)) (𝓝 0) := by
    simpa [Function.uncurry,origin] using
      ((smoothPath i).continuous.continuousAt (x:=((0:V),t))).tendsto
  exact k.eventually h

def along (i : I) (f : V → ℂ) (x : V) (t : ℝ) :=
  fderiv ℝ f (stretch i x t) (unitVector i)

def integral (i : I) (f : V → ℂ) (x : V) := ∫ t in (0:ℝ)..1, along i f x t

theorem smoothAt (i : I) (f : V → ℂ) (x : V) (t : ℝ)
    (h : goodAt f (stretch i x t)) :
    ContDiffAt ℝ ∞ (along i f).uncurry (x,t) :=
  ((h.1.fderiv_right (m:=∞) (by simp)).comp (x,t)
    (smoothPath i).contDiffAt).clm_apply contDiffAt_const

theorem smoothIntegral (i : I) {f : V → ℂ} (h : good f) :
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (integral i f) x := by
  obtain ⟨u,hu,o,m⟩ := mem_nhds_iff.mp (small i h)
  have c : ContDiffOn ℝ ∞ (along i f).uncurry (u ×ˢ uIcc (0:ℝ) 1) :=
    fun x k => (smoothAt i f _ _ (hu k.1 _ k.2)).contDiffWithinAt
  have p : ContDiffOn ℝ ∞ (integral i f) u :=
    ContDiffOn.parametric_intervalIntegral (n:=⊤) o c
  filter_upwards [o.mem_nhds m] with x hx using p.contDiffAt (o.mem_nhds hx)

end
end KSGerm