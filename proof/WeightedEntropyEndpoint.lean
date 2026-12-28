module
public import EntropyUpperBridge
public import CommonMenu
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Real
noncomputable section
/-- The exact two sides of (1) on the original minimum K, with explicit constants
and a common dimension threshold. No sampling, floor regularity or Stirling hypotheses. -/
theorem K_entropy_two_sided {D : ℝ} (hp : 0<D) (hh : D<1/2) (s : ℕ)
    (threshold : ⌈2/D⌉₊ ≤ s) (hs : 0<s) :
    (s*(1-entropyBits D)+bits s/2-lowerCostConstant D/log 2 ≤ bits (K s D hs hp.le)) ∧
    (bits (K s D hs hp.le) ≤ s*(1-entropyBits D)+(3/2)*bits s+upperCostConstant D/log 2) := by
  constructor
  · have hn : (⌈2/D⌉₊:ℝ)≤s := by exact_mod_cast threshold
    have hds:= (div_le_iff₀ hp).mp ((Nat.le_ceil (2/D)).trans hn)
    have h:=K_entropy_lower_nats hp hh hs (by linarith : 2≤D*s)
    have h2 : 0<log 2 := log_pos (by norm_num)
    unfold bits entropyBits
    apply (le_div_iff₀ h2).mpr
    field_simp
    linarith
  · exact entropy_upper_of_finite hp hh (fun _ hs hr=>K_common_upper hs hp hh hr) s threshold hs
#print axioms K_entropy_two_sided
end
end StructureCompetition.Angular.WeightedCube
