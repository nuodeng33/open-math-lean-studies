module

public import StructureCompetition.PencilSelection.ScaledRoots

/-!
# The parallel slope rescales like the quartic coordinate

PENCIL-SELECTION.md §§1–2. Work before division with both projected
determinants. The parallel direction needs only a nonzero restoring
factor and the two tests at the normalized data.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {s : ℝ} {D : Chart} {P : Prefix}

theorem scaled_eta (s : ℝ) (D : Chart) : (scaledChart s D).eta = s^17 * D.eta := by
  simp only [Chart.eta,scaledChart,scaledEntry,crossPair,crossTerm]
  ring

theorem scaled_k (hs : s ≠ 0) (P : Prefix) (D : Chart) :
    (scaledChart s D).k (scaledPrefix s P) = (s^14*(D.k P).1,s^15*(D.k P).2) := by
  rw [Chart.k,scaled_displacement hs,scaled_eta,Chart.k]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    scaledChart,scaledEntry] <;> field_simp <;> ring

theorem scaled_parallel (s : ℝ) (D : Chart) :
    wedge (scaledChart s D).linear.b (scaledChart s D).beta = s^17*wedge D.linear.b D.beta := by
  simp only [wedge,scaledChart,scaledEntry]
  ring

theorem scaled_lambda (hs : s ≠ 0) (P : Prefix) (D : Chart) :
    (scaledChart s D).lam (scaledPrefix s P) = s^4*D.lam P := by
  rw [Chart.lam,scaled_k hs,cLeft,scaled_parallel,Chart.lam,cLeft]
  simp only [wedge,scaledChart]
  field_simp

theorem GoodInfinity.scaled (h : GoodInfinity D P) (hs : s ≠ 0) :
    GoodInfinity (scaledChart s D) (scaledPrefix s P) := by
  constructor
  · rw [scaled_parallel]
    exact mul_ne_zero (pow_ne_zero _ hs) h.det
  rw [scaled_lambda hs]
  exact fun he => h.ne (mul_left_cancel₀ (pow_ne_zero 4 hs) he)

end
end StructureCompetition.PencilSelection
