module

public import NormalizedJacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! The finite-dimensional analytic graph in the form needed for the
normalized far-node equations. Graph membership is an iff on a common
neighborhood, not just existence of a selected analytic branch. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem regular_zero_graph (F : E × P → E) (x₀ : E) (p₀ : P)
    (hF : ContDiffAt ℝ ω F (x₀,p₀)) (h0 : F (x₀,p₀) = 0)
    (A : E ≃L[ℝ] E)
    (hA : HasFDerivAt (fun x => F (x,p₀)) (A : E →L[ℝ] E) x₀) :
    ∃ g : P → E, g p₀ = x₀ ∧ ContDiffAt ℝ ω g p₀ ∧
      (∀ᶠ p in 𝓝 p₀, F (g p,p) = 0) ∧
      ∀ᶠ z in 𝓝 (x₀,p₀), F z = 0 ↔ z.1 = g z.2 := by
  let G : E × P → E × P := fun z => (F z,z.2)
  have hg : ContDiffAt ℝ ω G (x₀,p₀) := hF.prodMk contDiff_snd.contDiffAt
  have hcenter : G (x₀,p₀) = (0,p₀) := by simp [G,h0]
  let D := fderiv ℝ G (x₀,p₀)
  have hD : HasFDerivAt G D (x₀,p₀) := (hg.differentiableAt (by simp)).hasFDerivAt
  let pr := ContinuousLinearMap.snd ℝ E P
  let pl := ContinuousLinearMap.fst ℝ E P
  let inl := ContinuousLinearMap.inl ℝ E P
  have hp : pr.comp D = pr := by
    exact (pr.hasFDerivAt.comp (x₀,p₀) hD).unique pr.hasFDerivAt
  have hinl : HasFDerivAt (fun x : E => (x,p₀)) inl x₀ := by
    simpa [inl] using (inl.hasFDerivAt (x := x₀)).add_const ((0 : E),p₀)
  have hx : (pl.comp D).comp inl = (A : E →L[ℝ] E) := by
    exact ((pl.hasFDerivAt.comp (x₀,p₀) hD).comp x₀ hinl).unique hA
  have hz (v : E × P) (hv : D v = 0) : v = 0 := by
    have hvp := congrArg (fun f : (E × P) →L[ℝ] P => f v) hp
    change (D v).2 = v.2 at hvp
    rw [hv] at hvp
    change (0 : P) = v.2 at hvp
    have hvx := congrArg (fun f : E →L[ℝ] E => f v.1) hx
    change (D (v.1,0)).1 = A v.1 at hvx
    rw [hvp, Prod.mk.eta, hv] at hvx
    exact Prod.ext (A.injective (hvx.symm.trans A.map_zero.symm)) hvp.symm
  have hi : Function.Injective D := by
    intro a b hab
    exact sub_eq_zero.mp (hz (a-b) (by rw [map_sub, hab, sub_self]))
  let L := (D.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  have hL : (L : (E × P) →L[ℝ] (E × P)) = D := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hDL : HasFDerivAt G (L : (E × P) →L[ℝ] (E × P)) (x₀,p₀) := hL ▸ hD
  let l := hg.toOpenPartialHomeomorph G hDL (by simp)
  let g := fun p : P => (l.symm (0,p)).1
  have hso : (x₀,p₀) ∈ l.source := hg.mem_toOpenPartialHomeomorph_source hDL (by simp)
  have hta : (0,p₀) ∈ l.target := hcenter ▸ hg.image_mem_toOpenPartialHomeomorph_target hDL (by simp)
  have hfwd (z : E × P) : l z = G z := rfl
  have hcen : l.symm (0,p₀) = (x₀,p₀) := by
    rw [← hcenter, ← hfwd]
    exact l.left_inv hso
  have hga : ContDiffAt ℝ ω g p₀ := by
    have hinv := hg.to_localInverse hDL (by simp)
    change ContDiffAt ℝ ω (fun z => l.symm z) (G (x₀,p₀)) at hinv
    rw [hcenter] at hinv
    have hj : ContDiffAt ℝ ω (fun p : P => ((0 : E),p)) p₀ :=
      contDiffAt_const.prodMk contDiff_id.contDiffAt
    exact contDiff_fst.contDiffAt.comp p₀ (hinv.comp p₀ hj)
  have hev : ∀ᶠ p in 𝓝 p₀, ((0 : E),p) ∈ l.target :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (l.open_target.mem_nhds hta)
  have hEval : ∀ᶠ p in 𝓝 p₀, F (g p,p) = 0 := by
    filter_upwards [hev] with p hp
    have H := l.right_inv hp
    rw [hfwd] at H
    have h₂ : (l.symm (0,p)).2 = p := congrArg Prod.snd H
    have h₁ : F (l.symm (0,p)) = 0 := congrArg Prod.fst H
    change F ((l.symm (0,p)).1,p) = 0
    have HH : ((l.symm (0,p)).1,p) = l.symm (0,p) := Prod.ext rfl h₂.symm
    rwa [HH]
  refine ⟨g, congrArg Prod.fst hcen, hga, hEval, ?_⟩
  filter_upwards [l.open_source.mem_nhds hso,
    (continuous_snd.continuousAt.tendsto : Tendsto Prod.snd (𝓝 (x₀,p₀)) (𝓝 p₀)).eventually hEval]
    with z hz hE
  constructor
  · intro hz0
    have H := l.left_inv hz
    rw [hfwd, show G z = (0,z.2) from Prod.ext hz0 rfl] at H
    exact (congrArg Prod.fst H).symm
  · intro hz0
    simpa only [← hz0, Prod.mk.eta] using hE

#print axioms IE28.regular_zero_graph

end
end IE28
