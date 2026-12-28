module
public import BinomialLogs

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real
noncomputable section
def lowerCostConstant (D : ℝ) : ℝ :=
  upperStir-2*lowerStir-(log (D/2)+log (1/2:ℝ))/2-log (1-D/(1-D))
/-- The lower half of (1) with explicit D-only constant and explicit dimension
threshold. All logs in this intermediate theorem are natural logs. -/
theorem K_entropy_lower_nats {D : ℝ} (hp : 0<D) (hD : D<1/2)
    {s : ℕ} (hs : 0<s) (hn : 2 ≤ D*s) :
    s*(log 2-binEntropy D) + log s/2 - lowerCostConstant D ≤ log (K s D hs hp.le : ℝ) := by
  let k := ⌊D*s⌋₊
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have he : (k:ℝ) ≤ D*s := Nat.floor_le (by positivity)
  have he' : D*s < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk' : (0:ℝ)<k := by linarith
  have hk : 0<k := by exact_mod_cast hk'
  have hn' : D*s < s/2 := by nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hD) hs']
  have hkn' : (k:ℝ)<s := by linarith
  have hkn : k<s := by exact_mod_cast hkn'
  have hr : 2*k ≤ s := by exact_mod_cast (show 2*(k:ℝ) ≤ s by linarith)
  have hlo : D/2 ≤ (k:ℝ)/s := (le_div_iff₀ hs').mpr (by linarith)
  have hup : (k:ℝ)/s ≤ D := (div_le_iff₀ hs').mpr he
  have hsum := log_shell_upper hp hD hk hkn hlo hup
  let V := ∑j∈range (k+1),(s.choose j:ℝ)
  have hB : 0<(s.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn.le)
  have hV : 0<V := lt_of_lt_of_le hB (shell_volume_window s k hr).1
  let c := 1-D/(1-D)
  have hc : 0<c := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  let q := 1-(k:ℝ)/(s-k+1)
  have hcq : c≤q := by
    dsimp [c,q]
    apply sub_le_sub_left
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hVle : V≤(s.choose k : ℝ)/c :=
    (shell_volume_window s k hr).2.trans (div_le_div_of_nonneg_left hB.le hc hcq)
  have hvlog := log_le_log hV hVle
  rw [Real.log_div hB.ne' hc.ne'] at hvlog
  have hK : 0 < (K s D hs hp.le : ℝ) := Nat.cast_pos.mpr (K_positive hs hp.le)
  have hfin := (K_finite_bounds hs hp.le).1
  have hnV : (↑(∑ j∈range (k+1),s.choose j) : ℝ) = V := by simp [V]
  change (2:ℝ)^s / (∑j∈range (k+1),s.choose j : ℕ) ≤ _ at hfin
  rw [hnV] at hfin
  have hfinlog := log_le_log (by positivity : 0<(2:ℝ)^s) ((div_le_iff₀ hV).mp hfin)
  rw [Real.log_pow,Real.log_mul hK.ne' hV.ne'] at hfinlog
  unfold lowerCostConstant;dsimp [c] at hvlog
  linarith

def entropyBits (D : ℝ) : ℝ := binEntropy D / log 2
def bits (n : ℕ) : ℝ := log n / log 2
/-- WEIGHTED-CUBE (1), lower bound: the correct +½ log₂(s) term, with O_D(1)
independent of s and no assumption other than 0<D<1/2. -/
theorem K_entropy_lower_bits {D : ℝ} (hp : 0<D) (hD : D<1/2) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ s : ℕ, N≤s → ∀hs:0<s,
      s*(1-entropyBits D) + bits s/2-C ≤ bits (K s D hs hp.le) := by
  refine ⟨lowerCostConstant D / log 2,⌈2/D⌉₊,?_⟩
  intro s hN hs
  have hc := Nat.le_ceil (2/D)
  have hN' : (⌈2/D⌉₊ : ℝ) ≤ s := by exact_mod_cast hN
  have ha := (div_le_iff₀ hp).mp (hc.trans hN')
  have h := K_entropy_lower_nats hp hD hs (by linarith)
  have h2 : 0<log 2 := Real.log_pos (by norm_num)
  unfold bits entropyBits
  apply (le_div_iff₀ h2).mpr
  field_simp
  linarith
end
end StructureCompetition.Angular.WeightedCube
