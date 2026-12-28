module
public import ShellVolume
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real Stirling
noncomputable section
def logCorrection (n : ℕ) : ℝ := log (stirlingSeq n) + log 2 / 2
def lowerStir : ℝ := log (√π) + log 2/2
def upperStir : ℝ := log (stirlingSeq 1) + log 2/2
theorem logCorrection_bounds {n : ℕ} (hn : 0<n) :
    lowerStir ≤ logCorrection n ∧ logCorrection n ≤ upperStir := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlow := log_le_log (by positivity : 0<√π) (sqrt_pi_le_stirlingSeq (n:=k+1) (Nat.succ_ne_zero _))
  have hu : stirlingSeq (k+1) ≤ stirlingSeq 1 := stirlingSeq'_antitone (Nat.zero_le k)
  have hhigh := log_le_log (stirlingSeq'_pos k) hu
  unfold lowerStir logCorrection upperStir
  constructor <;> linarith
theorem factorial_log_exact {n : ℕ} (hn : 0<n) :
    log (n.factorial : ℝ) = (n:ℝ)*log n - n + log n/2 + logCorrection n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h := log_stirlingSeq_formula n
  rw [Real.log_div hn'.ne' (Real.exp_pos 1).ne',Real.log_exp,Real.log_mul (by norm_num) hn'.ne'] at h
  unfold logCorrection;linarith
theorem mass_entropy_split {n k : ℕ} (hk : 0<k) (hkn : k<n) :
    (n:ℝ)*binEntropy ((k:ℝ)/n) =
      n*log n - k*log k - ((n-k:ℕ):ℝ)*log (n-k:ℕ) := by
  have hn : (0:ℝ)<n := by exact_mod_cast lt_trans hk hkn
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hd : (0:ℝ)<(n-k:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hsub : 1-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n := by rw [Nat.cast_sub hkn.le];field_simp
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_eq_neg,hsub]
  dsimp only
  rw [Real.log_div hk'.ne' hn.ne',Real.log_div hd.ne' hn.ne',Nat.cast_sub hkn.le]
  field_simp
  ring
/-- Exact finite Stirling identity with no hidden asymptotic approximation. -/
theorem binomial_log_exact {n k : ℕ} (hk : 0<k) (hkn : k<n) :
    log (n.choose k : ℝ) =
      (n:ℝ)*binEntropy ((k:ℝ)/n) - log n/2
      - (log ((k:ℝ)/n)+log (1-(k:ℝ)/n))/2
      + logCorrection n - logCorrection k - logCorrection (n-k) := by
  have hn : (0:ℝ)<n := by exact_mod_cast lt_trans hk hkn
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hd : (0:ℝ)<(n-k:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hf := congrArg (fun v : ℕ => (v:ℝ)) (Nat.choose_mul_factorial_mul_factorial hkn.le)
  simp only [Nat.cast_mul] at hf
  have he := congrArg Real.log hf
  have hb : (0:ℝ)<(n.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
  have hpos (m : ℕ) : (0:ℝ)<m.factorial := Nat.cast_pos.mpr m.factorial_pos
  rw [Real.log_mul (mul_pos hb (hpos k)).ne' (hpos _).ne',
      Real.log_mul hb.ne' (hpos k).ne',
      factorial_log_exact hk, factorial_log_exact (Nat.sub_pos_of_lt hkn),
      factorial_log_exact (lt_trans hk hkn)] at he
  have hsub : 1-(k:ℝ)/n = ((n-k:ℕ):ℝ)/n := by rw [Nat.cast_sub hkn.le];field_simp
  rw [mass_entropy_split hk hkn,hsub,Real.log_div hk'.ne' hn.ne',Real.log_div hd.ne' hn.ne']
  rw [Nat.cast_sub hkn.le] at he ⊢
  linarith

/-- When a round-down shell stays between D/2 and D, its size carries the true
minus-half-log correction with a constant independent of n. -/
theorem log_shell_upper {D : ℝ} (hD : 0<D) (hhalf : D<1/2)
    {n k : ℕ} (hk : 0<k) (hkn : k<n) (hl : D/2 ≤ (k:ℝ)/n) (hu : (k:ℝ)/n ≤ D) :
    log (n.choose k : ℝ) ≤ n*binEntropy D-log n/2+
      (upperStir-2*lowerStir-(log (D/2)+log (1/2:ℝ))/2) := by
  have hn : (0:ℝ)<n := by exact_mod_cast lt_trans hk hkn
  have hs0 : 0≤(k:ℝ)/n := by positivity
  have hum : binEntropy ((k:ℝ)/n) ≤ binEntropy D :=
    binEntropy_strictMonoOn.monotoneOn ⟨hs0,by linarith⟩ ⟨hD.le,by linarith⟩ hu
  have he := mul_le_mul_of_nonneg_left hum hn.le
  have hf := Real.log_le_log (by positivity : 0<D/2) hl
  have hg := Real.log_le_log (by norm_num : (0:ℝ)<1/2) (show 1/2 ≤ 1-(k:ℝ)/n by linarith)
  rw [binomial_log_exact hk hkn]
  linarith [(logCorrection_bounds (lt_trans hk hkn)).2,(logCorrection_bounds hk).1,
            (logCorrection_bounds (Nat.sub_pos_of_lt hkn)).1]
end
end StructureCompetition.Angular.WeightedCube
