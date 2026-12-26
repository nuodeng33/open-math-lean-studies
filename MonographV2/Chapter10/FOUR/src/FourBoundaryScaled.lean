import FourQuadratic
import Mathlib.Analysis.Calculus.ContDiff.Basic
open Polynomial Filter
open scoped Topology
namespace MF01.FourBoundary

noncomputable def normalizedH (j : Fin 7 → ℝ) (b u : ℝ) (i : ℕ) : ℝ :=
  (-1 : ℝ)^(8-i) * ((8 : ℕ).choose i : ℝ) +
  8*(-1 : ℝ)^(7-i) * ((7 : ℕ).choose i : ℝ) +
  (8/b) * ∑ n : Fin 7, j n * (-1 : ℝ)^(n.val-i) *
    (n.val.choose i : ℝ) * u^(7-n.val)

noncomputable def normalizedR (k : Fin 6 → ℝ) (u : ℝ) (i : ℕ) : ℝ :=
  ∑ n : Fin 6, k n * (-1 : ℝ)^(n.val-i) * (n.val.choose i : ℝ) * u^(5-n.val)

noncomputable def alphaBar (j : Fin 7 → ℝ) (b u : ℝ) : ℝ :=
  normalizedH j b u 3 - normalizedH j b u 6 * normalizedH j b u 5 / 2

noncomputable def zBar (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (b u : ℝ) : ℝ :=
  normalizedR k u 3 - normalizedH j b u 6 * normalizedR k u 5 / 2

theorem normalizedH_zero (j : Fin 7 → ℝ) (b : ℝ) :
    normalizedH j b 0 6 = -28 ∧ normalizedH j b 0 5 = 112 ∧
      normalizedH j b 0 3 = 224 := by
  norm_num [normalizedH, Fin.sum_univ_succ, Nat.choose]

theorem normalizedR_zero (k : Fin 6 → ℝ) :
    normalizedR k 0 3 = 10 * k 5 ∧ normalizedR k 0 5 = k 5 := by
  norm_num [normalizedR, Fin.sum_univ_succ, Nat.choose]
  ring

theorem boundary_normalized_limits (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (b : ℝ) :
    Tendsto (alphaBar j b) (𝓝 0) (𝓝 1792) ∧
      Tendsto (zBar j k b) (𝓝 0) (𝓝 (24*k 5)) := by
  have hH (i : ℕ) : Continuous fun u => normalizedH j b u i := by
    unfold normalizedH
    fun_prop
  have hR (i : ℕ) : Continuous fun u => normalizedR k u i := by
    unfold normalizedR
    fun_prop
  have hA : Continuous (alphaBar j b) := by
    unfold alphaBar
    fun_prop
  have hZ : Continuous (zBar j k b) := by
    unfold zBar
    fun_prop
  obtain ⟨h6,h5,h3⟩ := normalizedH_zero j b
  obtain ⟨r3,r5⟩ := normalizedR_zero k
  have ha : alphaBar j b 0 = 1792 := by simp [alphaBar,h6,h5,h3]; norm_num
  have hz : zBar j k b 0 = 24*k 5 := by simp [zBar,h6,r3,r5]; ring
  exact ⟨ha ▸ hA.continuousAt, hz ▸ hZ.continuousAt⟩
#print axioms normalizedH_zero
#print axioms normalizedR_zero
#print axioms boundary_normalized_limits
end MF01.FourBoundary
