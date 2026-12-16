import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import ParityHistJac
/-! Recovering the initial slice from the actual terminal value, including
when admissibility consists of arbitrary extra measurable guard cuts. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal
variable {C κ : ℝ}

def term (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) := baseMap D w r (Fin.last n)

def clean (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) : Set Base :=
  {v | (∀ i, run D w r v i ∈ slab D) ∧ EndData D r (term D w r v).1 (term D w r v).2}

def pre (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) :=
  Function.invFunOn (term D w r) (clean D w r)

def density (D : Dynamics ι) (w : Fin n → ι) (r : ℝ) (t : Base) :=
  jac D w r (Fin.last n) (pre D w r t)

theorem clean_path {v : Base} (h : v ∈ clean D w r) :
    path D w r (term D w r v).1 (term D w r v).2 (run D w r v) :=
  ⟨h.1,rfl,rfl,run_succ D w r v⟩

theorem bij_term (L : Local D) (hk : 0 ≤ D.k) (w : Fin n → ι) (r : ℝ) :
    BijOn (term D w r) (clean D w r) {u | EndData D r u.1 u.2} := by
  refine ⟨fun _ h => h.2,?_,?_⟩
  · intro v hv q hq he
    have h := clean_path hv
    rw [he] at h
    have hu := (inverse_exists_unique L hk hq.2 w).unique h (clean_path hq)
    exact congrArg (fun f : ListOf n => (f 0).2) hu
  · rintro ⟨s,y⟩ ht
    obtain ⟨z,hz,_⟩ := inverse_exists_unique L hk ht w
    have he : term D w r (z 0).2 = (s,y) := baseMap_last hz
    refine ⟨(z 0).2,⟨fun i => ?_,?_⟩,he⟩
    · rw [run_path hz i]
      exact hz.1 i
    · rw [he]
      exact ht

theorem pre_path (L : Local D) (hk : 0 ≤ D.k) (e : EndData D r s y) (w : Fin n → ι) :
    path D w r s y (run D w r (pre D w r (s,y))) := by
  have h := (bij_term L hk w r).surjOn
  have he : (s,y) ∈ {t : Base | EndData D r t.1 t.2} := e
  have hp := clean_path (h.mapsTo_invFunOn he)
  rw [h.rightInvOn_invFunOn he] at hp
  exact hp

theorem compare_density (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) (e : EndData D r s y) (w : Fin n → ι) :
    0 < density D w r (s,y) ∧ 0 < density D w 0 (s,y) ∧
    |density D w r (s,y) / density D w 0 (s,y) - 1| ≤ ratioCost G C κ * r :=
  (C7 L G c e (pre_path L hk e w) (pre_path L hk (zero_end e) w) (Fin.last n)).2.2

theorem forward_nonzero (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) {v : Base} (hv : v ∈ clean D w r) :
    DifferentiableAt ℝ (term D w r) v ∧ (fderiv ℝ (term D w r) v).det ≠ 0 := by
  have hh := C7 L G c hv.2 (clean_path hv) (pre_path L hk (zero_end hv.2) w) (Fin.last n)
  have hp : 0 < |(fderiv ℝ (term D w r) v).det|⁻¹ := hh.2.2.1
  exact ⟨hh.1,abs_pos.mp (inv_pos.mp hp)⟩

/-- There is no assumed density formula and no differentiation of a
piecewise selector: this is ordinary Haar change of variables for each
unguarded smooth word restricted to any measurable admissible subcell. -/
theorem inverse_integration (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) {E : Set Base} (hm : MeasurableSet E) (he : E ⊆ clean D w r)
    (f : Base → ℝ≥0∞) :
    ∫⁻ v in E, f (term D w r v) ∂volume =
    ∫⁻ t in term D w r '' E, ENNReal.ofReal (density D w r t) * f t ∂volume := by
  have hi := (bij_term L hk w r).injOn
  haveI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod]; infer_instance
  haveI : Measure.IsAddHaarMeasure (volume : Measure Base) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun v hv => (forward_nonzero L hk c G (he hv)).1.hasFDerivAt.hasFDerivWithinAt)
    (hi.mono he)]
  refine setLIntegral_congr_fun hm ?_
  intro v hv
  dsimp only
  unfold density pre jac
  rw [hi.leftInvOn_invFunOn (he hv),←mul_assoc]
  have ha := abs_pos.mpr (forward_nonzero L hk c G (he hv)).2
  change f _ = ENNReal.ofReal |(fderiv ℝ (term D w r) v).det| *
    ENNReal.ofReal |(fderiv ℝ (term D w r) v).det|⁻¹ * f _
  rw [← ENNReal.ofReal_mul ha.le,mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,one_mul]

end MAIS.CoinLine.Parity.History

