module
public import EntropyLower
public import ShellNumerics
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real
noncomputable section
def upperJBound (D : ℝ) : ℕ := ⌈(512/D)*log (512/D)⌉₊
def upperShellLoss (D : ℝ) : ℝ := -log (D/2)-lowerStir+2*upperStir

theorem simplex_entropy_round {D p : ℝ} (hD : 0<D) (hh : D<1/2)
    (hl : D/2≤p) (hu : p≤D) :
    binEntropy D - binEntropy p ≤ (-log (D/2))*(D-p) := by
  rcases hu.eq_or_lt with rfl|lt
  · simp
  have hd : DifferentiableOn ℝ binEntropy (Set.Ioo p D) := by
    intro x hx
    exact (differentiableAt_binEntropy (by linarith [hx.1]) (by linarith [hx.2])).differentiableWithinAt
  obtain ⟨c,mc,eq⟩:=exists_deriv_eq_slope binEntropy lt binEntropy_continuous.continuousOn hd
  rw [deriv_binEntropy] at eq
  have h₁:=log_nonpos (show 0≤1-c by linarith [mc.2]) (show 1-c≤1 by linarith [mc.1])
  have h₂:=log_le_log (by linarith : 0<D/2) (show D/2≤c by linarith [mc.1])
  have h₃:= (eq_div_iff (by linarith : D-p≠0)).mp eq
  linarith [mul_le_mul_of_nonneg_right (show log (1-c)-log c≤ -log (D/2) by linarith) (sub_nonneg.mpr lt.le)]

theorem log_shell_lower {D : ℝ} (hp : 0<D) (hh : D<1/2) {s k : ℕ} (hk : 0<k)
    (hks : k<s) (hl : D/2≤(k:ℝ)/s) (hu : (k:ℝ)/s≤D) (near : D*s≤k+1) :
    s*binEntropy D - log s/2 - upperShellLoss D ≤ log (s.choose k : ℝ) := by
  have hs : (0:ℝ)<s := by exact_mod_cast lt_trans hk hks
  have h₁ := simplex_entropy_round hp hh hl hu
  have hp₁ : 0 < (k:ℝ)/s := by positivity
  have hq : (k:ℝ)/s*s = k := div_mul_cancel₀ _ hs.ne'
  have hlog : 0≤ -log (D/2) := neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  have hdiff : (D-(k:ℝ)/s)*s ≤ 1 := by nlinarith only [near,hq]
  have he : (binEntropy D-binEntropy ((k:ℝ)/s))*s ≤ -log (D/2) := by
    calc
      _ ≤ (-log (D/2)*(D-(k:ℝ)/s))*s := mul_le_mul_of_nonneg_right h₁ hs.le
      _ = (-log (D/2))*((D-(k:ℝ)/s)*s) := mul_assoc .. 
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hdiff hlog
  have a := log_nonpos hp₁.le (show (k:ℝ)/s≤1 by linarith)
  have b := log_nonpos (show 0≤1-(k:ℝ)/s by linarith) (show 1-(k:ℝ)/s≤1 by linarith)
  rw [binomial_log_exact hk hks]
  unfold upperShellLoss
  nlinarith only [he,a,b,(logCorrection_bounds (lt_trans hk hks)).1,(logCorrection_bounds hk).2,
    (logCorrection_bounds (Nat.sub_pos_of_lt hks)).2]

theorem shellJ_bounded_D {D : ℝ} (hp : 0<D) (hh : D<1/2) {s k : ℕ} (hs : 0<s)
    (hl : D/2 ≤ (k:ℝ)/s) (hu : (k:ℝ)/s≤D) : shellJ (shellDelta s k) ≤ upperJBound D := by
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hδ : shellDelta s k = ((k:ℝ)/s)/32 := by unfold shellDelta;ring
  have hδp : 0<shellDelta s k := by rw [hδ];linarith
  have low : D/64 ≤ shellDelta s k := by rw [hδ];linarith
  have hi : shellDelta s k≤1 := by rw [hδ];linarith
  have hA : 8/shellDelta s k ≤ 512/D := (div_le_div_iff₀ hδp hp).mpr (by linarith)
  have one : 1 ≤ 8/shellDelta s k := (le_div_iff₀ hδp).mpr (by linarith)
  exact Nat.ceil_mono (mul_le_mul hA (log_le_log (by linarith) hA) (log_nonneg one) (by positivity))
#print axioms log_shell_lower
#print axioms shellJ_bounded_D
end
end StructureCompetition.Angular.WeightedCube
