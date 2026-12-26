module

public import TensorFrontiers.TR19.Effective.Codes
public import TensorFrontiers.TR19.Effective.Parameters
public import TensorFrontiers.TR19.Grid

/-!
# An exact output format with integer and rational data only

The coefficient box contains an equation for the optimum. The same
two-coordinate projection separates any two distinct real roots in
that entire box. This version never asks for a real root during the
construction, even for the purpose of bounding an isolation radius.
-/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact TensorFrontiers.TR19.Grid Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective

structure Output where
  coefficients : List ℤ
  lower : ℚ
  upper : ℚ
  deriving Repr

/-- The integers encode a polynomial in increasing powers. -/
def Output.Contains (o : Output) (s : ℝ) : Prop :=
  s ∈ Set.Icc (o.lower : ℝ) (o.upper : ℝ) ∧
  (decode o.coefficients).eval₂ (Int.castRingHom ℝ) s = 0

/-- The interval is positive, both endpoints are strict and the
represented real number is the unique real root in the closed interval. -/
def Output.Identifies (o : Output) (r : ℝ) : Prop :=
  decode o.coefficients ≠ 0 ∧ 0 < o.lower ∧
  (o.lower : ℝ) < r ∧ r < (o.upper : ℝ) ∧
  ∀ s : ℝ, o.Contains s ↔ s = r

theorem Output.unique {o : Output} {r : ℝ} (h : o.Identifies r) :
    ∃! s, o.Contains s :=
  ⟨r,(h.2.2.2.2 _).mpr rfl,fun s hs => (h.2.2.2.2 s).mp hs⟩

variable {d : ℕ} (f : ℕ → ℕ) (n : Fin d → ℕ)

/-- Only natural recursion, polynomial coefficient lists, and a rational grid. -/
def enumerate : Output :=
  let size := rootSize f n
  let gap := gapStep f size
  let mid := gK n (resolution n gap)
  ⟨universal size, mid - gap/2, mid + gap/2⟩

theorem width : (enumerate f n).upper - (enumerate f n).lower =
    gapStep f (rootSize f n) := by
  simp only [enumerate]
  ring

variable (hf : ValidBound f) (hn : ∀ i, 0 < n i)
include hf hn

private theorem small_step : (gapStep f (rootSize f n) : ℝ) < tau n ^ 2 := by
  obtain ⟨p,hp,hp',hx⟩ := ratio_root f n hf hn
  have hpos := sq_pos_of_pos (tau_pos n hn)
  have hz : (X : ℤ[X]).eval₂ (Int.castRingHom ℝ) 0 = 0 := by rw [eval₂_X]
  have hs := separated f hf hp hp' (Split.box_X (size_pos f n)) X_ne_zero hx hz hpos.ne'
  rwa [sub_zero, abs_of_pos hpos] at hs

omit hf in
private theorem inside :
    ((enumerate f n).lower : ℝ) < tau n ^ 2 ∧
      tau n ^ 2 < ((enumerate f n).upper : ℝ) := by
  let δ := gapStep f (rootSize f n)
  have hm := margin n δ (gapStep_pos f _)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (grid_error n hn _ (resolution_pos n δ))
  change ((gK n (resolution n δ) - δ / 2 : ℚ) : ℝ) < tau n ^ 2 ∧
    tau n ^ 2 < ((gK n (resolution n δ) + δ / 2 : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [hm,h₁,h₂]

theorem enumerate_correct : (enumerate f n).Identifies (tau n ^ 2) := by
  obtain ⟨p,hp,hp',hx⟩ := ratio_root f n hf hn
  have hw := congrArg (fun t : ℚ => (t : ℝ)) (width f n)
  push_cast at hw
  obtain ⟨hl,hu⟩ := inside f n hn
  refine ⟨universal_ne _,?_,hl,hu,fun s => ⟨?_,?_⟩⟩
  · apply (Rat.cast_pos (K := ℝ)).mp
    linarith only [hw,hu,small_step f n hf hn]
  · rintro ⟨⟨h₁,h₂⟩,hs⟩
    obtain ⟨q,hq,hq',hy⟩ := (universal_root (rootSize f n) s).mp hs
    by_contra he
    have hg := separated f hf hq hq' hp hp' hy hx he
    apply hg.not_ge
    rw [abs_le]
    constructor <;> linarith only [hl,hu,h₁,h₂,hw]
  rintro rfl
  exact ⟨⟨hl.le,hu.le⟩,(universal_root _ _).mpr ⟨p,hp,hp',hx⟩⟩

end TensorFrontiers.TR19.Effective
