module

public import StructureCompetition.SignedGluing.Restored

/-!
# A quantitative range for moving the prefix

SIGNED-GLUING.md §2. The same maximum controls the numerical shift,
all six square changes and the change of the base coefficient vector.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def cutoff (K : ℝ) := 1/((2*K+1)*K)

def magnitude (K : ℝ) := max K (max ((2*K+1)*K) (costFactor K))

variable {A : Set TrialSpace} {P Q : Prefix} {σ : Bool} {K e : ℝ}

theorem cutoff_pos (hk : 1 ≤ K) : 0 < cutoff K := by
  have h := zero_lt_one.trans_le hk
  unfold cutoff
  positivity

theorem cutoff_le (hk : 1 ≤ K) : cutoff K ≤ 1 := by
  have h := zero_lt_one.trans_le hk
  rw [cutoff,div_le_iff₀ (by positivity)]
  nlinarith only [hk]

theorem chosen_regular (hk : 1 ≤ K) (hi : |P.h|⁻¹ ≤ K) (hh : P.h ≠ 0)
    (he : e < cutoff K) (hs : |shift P σ e| ≤ (2*K+1)*e) : (chosen P σ e).h ≠ 0 := by
  have h := zero_lt_one.trans_le hk
  have ht := (lt_div_iff₀ (by positivity : 0 < (2*K+1)*K)).mp he
  intro hz
  rw [chosen,vary_h] at hz
  have hn : shift P σ e = -P.h := eq_neg_of_add_eq_zero_right hz
  rw [hn,abs_neg] at hs
  have hl : 1 ≤ K * |P.h| := (inv_le_iff_one_le_mul₀ (abs_pos.mpr hh)).mp hi
  linarith only [ht,hl,mul_le_mul_of_nonneg_right hs h.le]

theorem magnitude_one (hk : 1 ≤ K) : 1 ≤ magnitude K := hk.trans (le_max_left ..)

theorem tolerance_changes (hk : 1 ≤ K) (hn : |residue P| ≤ K) (he : 0 < e)
    (he' : e ≤ 1) (hs : |shift P σ e| ≤ (2*K+1)*e) :
    e ≤ magnitude K * rate (residue P) e ∧
    |shift P σ e| ≤ magnitude K * rate (residue P) e ∧
    costFactor K*rate (residue P) e ≤ magnitude K * rate (residue P) e ∧
    magnitude K * rate (residue P) e ≤ magnitude K := by
  have hm : 0 ≤ magnitude K := zero_le_one.trans (magnitude_one hk)
  have hr := rate_nonneg (residue P) he.le
  have ha := rate_covers _ he.le (scale_bound hk hn he')
  have hb : rate (residue P) e ≤ 1 :=
    (rate_le_sqrt _ he.le).trans (by simpa using Real.sqrt_le_sqrt he')
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr),hs.trans ?_,
    mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hr,
    mul_le_of_le_one_right hm hb⟩
  apply (mul_le_mul_of_nonneg_left ha (by linarith only [hk] : 0 ≤ 2*K+1)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hr

end
end StructureCompetition.SignedGluing
