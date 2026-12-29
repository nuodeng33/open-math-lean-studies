import QProfile
import SignInput

noncomputable section
open Matrix MeasureTheory Filter Topology SignEnergy
open scoped Classical
namespace MixedPeriods

abbrev Direction := Slot → ℝ
abbrev Request := Slot → Direction

/-- One pair of complex covectors per position, chosen using only the
    direction at that position, a common approximation order and a base point. -/
abbrev Device (Ω : Type) := Slot → Direction → ℕ → Ω → Slot → ℂ × ℂ

def bundle {Ω : Type} (d : Device Ω) (X : Request) (k : ℕ) (x : Ω) : Forms Slot where
  u i j := (d i (X i) k x j).1
  v i j := (d i (X i) k x j).2

variable {Ω : Type} [MeasurableSpace Ω]

def Fits (μ : Measure Ω) (d : Device Ω) (X : Request) (y : ℝ) :=
  Tendsto (fun k => table μ (bundle d X k) (fun _ => true)) atTop (𝓝 y)

theorem fits_nonneg {μ : Measure Ω} {d : Device Ω} {X : Request} {y : ℝ}
    (h : Fits μ d X y) : 0 ≤ y :=
  ge_of_tendsto h (Eventually.of_forall fun _ => table_ok _ _ _)

def axis (σ : Order21) (y : Direction) : Request :=
  fun i => match σ.symm i with
    | none => y
    | some j => fun r => if r = some j then 1 else 0

def color (σ : Order21) (s : Cell → Bool) (y : Hue → ℝ) : Request :=
  fun i => match σ.symm i with
    | none => fun r => match r with
      | none => 0
      | some (h,j) => if j=0 then y h else 0
    | some j => fun r => if r = some (j.1,0) then (if s j then -1 else 1) else 0

def output (g : Slot → Slot → ℝ) (z : Order21 → ℝ) (σ : Order21) : Direction
  | none => z σ
  | some j => g (σ none) (σ (some j))

structure Geometry (μ : Measure Ω) (d : Device Ω)
   (D : ℕ) (f : Paint → ℝ) (g : Slot → Slot → ℝ)
    (z : Order21 → ℝ) (a : ℕ) : Prop where
  origin : f (fun _ => none) = D
  cshape : ∀ σ A, (parities A = ∅ → 1 ≤ coefs f σ A ^ 2) ∧
      (parities A ≠ ∅ → coefs f σ A = 0)
  vshape : ∀ σ j A, (parities A = {j} → 1 ≤ linearCoefs f σ j A ^ 2) ∧
      (parities A ≠ {j} → linearCoefs f σ j A = 0)
  pair : ∀ (σ : Order21) (p q : Cell), p ≠ q → parities {p,q} = ∅ →
    coefs f σ {p,q} = g (σ (some p)) (σ (some q))
  orient : ∀ σ, z σ ^ 2 = (a : ℝ)^2
  independent : ∀ σ (y : Direction), (∑ j, y j ^ 2) ≤ 1 →
    Fits μ d (axis σ y) ((D : ℝ) + ∑ j, output g z σ j * y j)
  groups : ∀ σ s (y : Hue → ℝ), (∑ j, y j ^ 2) ≤ 1 →
    Fits μ d (color σ s y)
      (evaluate (coefs f σ) s + ∑ j, evaluate (linearCoefs f σ j) s * y j)

variable {μ : Measure Ω} {d : Device Ω} {D a : ℕ}
  {f : Paint → ℝ} {g : Slot → Slot → ℝ} {z : Order21 → ℝ}

theorem axisNorm (h : Geometry μ d D f g z a) (σ : Order21) :
    (a:ℝ)^2 + (∑ j : Cell, g (σ none) (σ (some j)) ^ 2) ≤ (D:ℝ)^2 := by
  have r := support_ball (D:ℝ) (output g z σ)
    (fun y hy => fits_nonneg (h.independent σ y hy))
  rw [Fintype.sum_option] at r
  simpa only [output,h.orient] using r

theorem groupsOk (h : Geometry μ d D f g z a) (σ : Order21) :
    Tests (coefs f σ) (linearCoefs f σ) :=
  fun s y hy => fits_nonneg (h.groups σ s y hy)

end MixedPeriods
