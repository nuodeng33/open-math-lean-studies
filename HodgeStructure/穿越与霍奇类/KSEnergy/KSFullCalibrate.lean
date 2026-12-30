import KSFullTransport

namespace KSFull
open KSClifford KSEnergy MeasureTheory
open scoped Matrix
noncomputable section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : X → Type*} [∀ x, Fintype (L x)] {F : ∀ x, L x → M ℝ}
    {s : ℝ} {p q a p' q' a' : VR}

def proportional (s : ℝ) := fun i j k l => s * zL ℝ i j k l

theorem chargeProportional (s : ℝ) (a : VR) (h : (fibre ℝ).dot a a = 1) :
    charge (proportional s) ((fibre ℝ).invPlane a) = s * (-8192000) :=
  (linearCharge _ (zL ℝ) s).trans (congrArg (s*·) (chargeExact a h))

attribute [local irreducible] KSEnergy.faithful

theorem bound (record : recorded μ (fun x => uSquare (F x)) (proportional s))
    (fr : (fibre ℝ).frame p q a) (g : faithful ((fibre ℝ).metric p q a))
    (skew : ∀ x i, (F x i)ᵀ = -F x i)
    (hi : Integrable (fun x => intensity ((fibre ℝ).metric p q a) (F x)) μ) :
    4096000 * s ≤ ∫ x, intensity ((fibre ℝ).metric p q a) (F x) ∂μ := by
  have h := integratedLower (F:=F) (L:=L) record ((fibre ℝ).matched fr) g skew hi
  rw [chargeProportional _ _ fr.2.1] at h
  linarith

theorem calibration [μ.IsOpenPosMeasure]
    (record : recorded μ (fun x => uSquare (F x)) (proportional s))
    (fr : (fibre ℝ).frame p q a) (g : faithful ((fibre ℝ).metric p q a))
    (skew : ∀ x i, (F x i)ᵀ = -F x i) :
    (∀ x, hyper ((fibre ℝ).rotation p q) ((fibre ℝ).invPlane a) (F x)) ↔
    HasValue μ (fun x => intensity ((fibre ℝ).metric p q a) (F x)) (4096000 * s) := by
  have e : (-1/2) * charge (proportional s) ((fibre ℝ).invPlane a) = 4096000*s := by
    rw [chargeProportional _ _ fr.2.1]
    ring
  rw [←e]
  exact ⟨totalEnergy (F:=F) (L:=L) record ((fibre ℝ).matched fr) g skew,
         integratedSharp (F:=F) (L:=L) record ((fibre ℝ).matched fr) g skew⟩

theorem nonnegative [μ.IsOpenPosMeasure]
    (record : recorded μ (fun x => uSquare (F x)) (proportional s))
    (fr : (fibre ℝ).frame p q a) (g : faithful ((fibre ℝ).metric p q a))
    (skew : ∀ x i, (F x i)ᵀ = -F x i)
    (initial : ∀ x, hyper ((fibre ℝ).rotation p q) ((fibre ℝ).invPlane a) (F x)) :
    0 ≤ s ∧ (s=0 ↔ ∀ x i, F x i = 0) := by
  have e := (calibration (F:=F) (L:=L) record fr g skew).mp initial
  have u (x : X) : 0 ≤ intensity ((fibre ℝ).metric p q a) (F x) :=
    Finset.sum_nonneg fun _ _ => noLoss g _
  have t := integral_nonneg (μ:=μ) u
  rw [e.value] at t
  refine ⟨by linarith,?_,?_⟩
  · intro z x i
    rw [z,mul_zero] at e
    have h := e.zero u x
    rw [intensity,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => noLoss g _)] at h
    exact (vanishes g _).mp (h i (Finset.mem_univ _))
  intro z
  have y := e.value
  simp [intensity,z,energyZero] at y
  linarith

theorem sameMetric [μ.IsOpenPosMeasure]
    (record : recorded μ (fun x => uSquare (F x)) (proportional s))
    (fr : (fibre ℝ).frame p q a) (g : faithful ((fibre ℝ).metric p q a))
    (skew : ∀ x i, (F x i)ᵀ = -F x i)
    (initial : ∀ x, hyper ((fibre ℝ).rotation p q) ((fibre ℝ).invPlane a) (F x))
    (fr' : (fibre ℝ).frame p' q' a')
    (m : (fibre ℝ).metric p' q' a' = (fibre ℝ).metric p q a) :
    ∀ x, hyper ((fibre ℝ).rotation p' q') ((fibre ℝ).invPlane a') (F x) := by
  have b := (fibre ℝ).matched fr'
  rw [m] at b
  apply (moveCriterion (F:=F) (L:=L) record ((fibre ℝ).matched fr) b g skew initial).mpr
  rw [chargeProportional _ _ fr'.2.1,chargeProportional _ _ fr.2.1]

end
end KSFull
