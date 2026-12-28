module

public import StructureCompetition.PencilSelection.ScaledChart

/-!
# The strict end conditions survive the restoring scale

PENCIL-SELECTION.md §§1–2. The two critical positions have weight four.
The determinant and the two scales have weights 21, 20 and 12.
The entire final intercept has weight 29.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {s : ℝ} {D : Chart} {P : Prefix} {x : ℝ}

theorem scaled_mass (s x : ℝ) (P : Prefix) (D : Chart) :
    (scaledChart s D).mass (scaledPrefix s P) (s^4*x) = s^29*D.mass P x := by
  rw [Chart.mass,scaled_fiber,Chart.mass]
  simp only [crossTerm,scaledEntry]
  ring

theorem scaled_det (s x : ℝ) (P : Prefix) (D : Chart) :
    (scaledChart s D).det (scaledPrefix s P) (s^4*x) = s^21*D.det P x := by
  rw [Chart.det,scaled_fiber,Chart.det]
  simp only [wedge,scaledEntry,scaledChart]
  ring

theorem scaled_alpha (hs : s ≠ 0) (x : ℝ) (P : Prefix) (D : Chart) :
    (scaledChart s D).alpha (scaledPrefix s P) (s^4*x) = s^20*D.alpha P x := by
  rw [Chart.alpha,scaled_mass,scaled_fiber,scaled_displacement hs,scaled_det,Chart.alpha]
  simp only [wedge,scaledEntry]
  field_simp
  ring

theorem scaled_nu (hs : s ≠ 0) (x : ℝ) (P : Prefix) (D : Chart) :
    (scaledChart s D).nu (scaledPrefix s P) (s^4*x) = s^12*D.nu P x := by
  rw [Chart.nu,scaled_mass,scaled_displacement hs,scaled_det,Chart.nu]
  simp only [wedge,scaledChart]
  field_simp

theorem scaled_last (hs : s ≠ 0) (x : ℝ) (P : Prefix) (D : Chart) :
    (scaledChart s D).j (scaledPrefix s P) (s^4*x) = s^29*D.j P x := by
  rw [Chart.j,scaled_mass,scaled_residue,scaled_nu hs,scaled_alpha hs,Chart.j]
  simp only [scaledChart]
  ring

theorem GoodRoot.scaled (h : GoodRoot D P x) (hs : s ≠ 0) :
    GoodRoot (scaledChart s D) (scaledPrefix s P) (s^4*x) := by
  constructor
  · rw [scaled_fiber,scaledEntry,h.root,mul_zero]
  · change 2*(s^4*x)+s^4*D.linear.p ≠ 0
    rw [show 2*(s^4*x)+s^4*D.linear.p = s^4*(2*x+D.linear.p) by ring]
    exact mul_ne_zero (pow_ne_zero _ hs) h.simple
  · rw [scaled_det];exact mul_ne_zero (pow_ne_zero _ hs) h.det
  · rw [scaled_alpha hs];exact mul_ne_zero (pow_ne_zero _ hs) h.alpha
  rw [scaled_last hs];exact mul_ne_zero (pow_ne_zero _ hs) h.j

end
end StructureCompetition.PencilSelection
