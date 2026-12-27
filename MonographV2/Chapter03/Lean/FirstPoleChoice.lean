import FirstPoleRescale
import BReflection.WeightedPriority

/-! On the physical valuation, choose a coefficient of the actual twelfth
before taking any residue. Ties are resolved in the order 10,9,5,6,8,7. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Six
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 17000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (T : Six K)

def slots : Fin 6 → K := ![T.a,T.b,T.g,T.f,T.d,T.z]
def weights : Fin 6 → ℕ := ![2,3,7,6,4,5]

theorem weighted_slot (r : K) (j : Fin 6) :
    slots (T.atScale r) j = r^(weights j)*slots T j := by fin_cases j <;> rfl

theorem slots_bounded : bounded v T ↔ ∀ i, v (slots T i) ≤ 1 := by
  constructor
  · rintro ⟨ha,hb,hd,hz,hf,hg⟩ i
    fin_cases i
    · exact ha
    · exact hb
    · exact hg
    · exact hf
    · exact hd
    · exact hz
  · intro h
    exact ⟨h 0,h 1,h 4,h 5,h 3,h 2⟩

theorem positive (i : Fin 6) : 0 < weights i := by fin_cases i <;> decide

theorem choose_scale [IsAlgClosed K] (h : ¬bounded v T) :
    ∃ (r : K) (k : Fin 6), r ≠ 0 ∧ v r < 1 ∧ bounded v (T.atScale r) ∧
      slots (T.atScale r) k = 1 ∧ ∀ i, i<k → v (slots (T.atScale r) i)<1 := by
  rw [slots_bounded] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,hk,hm,hs⟩ := positive_weight_max_first weights positive
    (fun i => v (slots T i)) ⟨j,(zero_lt_one.trans hj).ne'⟩
  have hk0 : slots T k ≠ 0 := v.ne_zero_iff.mp hk
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (slots T k) (positive k)
  have hu0 : u ≠ 0 := by
    intro e
    rw [e,zero_pow (positive k).ne'] at hu
    exact hk0 hu.symm
  have vu : 0 < v u := pos_of_ne_zero (v.ne_zero_iff.mpr hu0)
  have cmp (i : Fin 6) : (v (slots T k))^weights i = (v u ^ weights i)^weights k := by
    rw [←hu,map_pow,←pow_mul,←pow_mul,Nat.mul_comm]
  have weak (i : Fin 6) : v (slots T i) ≤ v u ^ weights i := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (positive k).ne').mp
    rw [←cmp i]
    exact hm i
  have high : 1 < v u := by
    by_contra! h
    exact (not_lt_of_ge ((weak j).trans (pow_le_one₀ zero_le h))) hj
  have step (i : Fin 6) : v (slots (T.atScale u⁻¹) i) =
      (v u ^ weights i)⁻¹ * v (slots T i) := by
    rw [weighted_slot,map_mul,map_pow,map_inv₀,inv_pow]
  refine ⟨u⁻¹,k,inv_ne_zero hu0,?_,?_,?_,?_⟩
  · rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ high
  · rw [slots_bounded]
    intro i
    rw [step]
    have ht := mul_le_mul_of_nonneg_left (weak i) (zero_le : 0 ≤ (v u ^ weights i)⁻¹)
    rwa [inv_mul_cancel₀ (pow_ne_zero _ vu.ne')] at ht
  · rw [weighted_slot,inv_pow,hu,inv_mul_cancel₀ hk0]
  · intro i hi
    have lt : v (slots T i) < v u ^ weights i := by
      apply (pow_lt_pow_iff_left₀ zero_le zero_le (positive k).ne').mp
      rw [←cmp i]
      exact hs i hi
    rw [step]
    have ht := mul_lt_mul_of_pos_left lt (inv_pos.mpr (pow_pos vu (weights i)))
    rwa [inv_mul_cancel₀ (pow_ne_zero _ vu.ne')] at ht

#print axioms weighted_slot
#print axioms slots_bounded
#print axioms choose_scale
end
end MultiplicationBudget.BReflection.GeometricMass.Six
