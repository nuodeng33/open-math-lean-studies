import VolumeSections
import Mathlib.Data.Nat.Cast.Order.Ring
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- Exactly the conservative maximizing-sign fraction in the paper. -/
def anchorLower (r s : ℝ) : ℝ :=
  if 1+s≤r then 1 else if 1≤r ∧ s≤1+r then 1/2 else 0

def roundedP (U r s : ℕ) : ℕ :=
  if U+s≤r then U else min r ((U+r-s)/2)

def roundedA (U r s : ℕ) : ℕ :=
  if U+s≤r then U else if roundedP U r s=0 then 0 else if U≤r then U/2 else 0

def scaleNat (U v : ℕ) : ℝ := (v:ℝ)/U

theorem scaleNat_nonneg (U v : ℕ) : 0≤scaleNat U v := by
  unfold scaleNat
  positivity

theorem scaleNat_mono (U : ℕ) {v w : ℕ} (h : v≤w) : scaleNat U v ≤ scaleNat U w := by
  unfold scaleNat
  gcongr

theorem roundedP_bound (U r s : ℕ) (hU : 0<U) :
    scaleNat U (roundedP U r s) ≤ sectionLower (scaleNat U r) (scaleNat U s) := by
  have hUp : 0<(U:ℝ) := by exact_mod_cast hU
  by_cases h : U+s≤r
  · have hh : 1+scaleNat U s≤scaleNat U r := by
      unfold scaleNat
      apply (le_div_iff₀ hUp).mpr
      have hh' : (U:ℝ)+(s:ℝ)≤r := by exact_mod_cast h
      linarith [div_mul_cancel₀ (s:ℝ) hUp.ne']
    have hl : 1≤scaleNat U r := by linarith [scaleNat_nonneg U s]
    have hm : (1+scaleNat U r-scaleNat U s)/2≥1 := by linarith
    unfold roundedP sectionLower
    rw [ite_eq_left h]
    have hh0 : min (scaleNat U r) ((1+scaleNat U r-scaleNat U s)/2)≥1 := le_min hl hm
    rw [min_eq_left hh0,max_eq_right zero_le_one]
    simp [scaleNat,hUp.ne']
  · unfold roundedP
    rw [ite_eq_right h]
    by_cases hs : U+r≤s
    · have hh : U+r-s=0 := by omega
      simp only [hh,Nat.zero_div,min_eq_right (Nat.zero_le r)]
      simpa [scaleNat] using sectionLower_nonneg (scaleNat U r) (scaleNat U s)
    · have ht : s≤U+r := by omega
      let z := (U+r-s)/2
      have hz : 2*z≤U+r-s := by dsimp [z]; omega
      have hv : min r z≤z := min_le_right _ _
      have hzu : z≤U := by dsimp [z]; omega
      have hmin1 : scaleNat U (min r z) ≤ 1 := by
        have h0 : scaleNat U (min r z)≤scaleNat U U := scaleNat_mono U (hv.trans hzu)
        simpa [scaleNat,hUp.ne'] using h0
      have hminr : scaleNat U (min r z) ≤ scaleNat U r :=
        scaleNat_mono U (min_le_left _ _)
      have hmins : scaleNat U (min r z) ≤ (1+scaleNat U r-scaleNat U s)/2 := by
        apply le_trans (scaleNat_mono U hv)
        unfold scaleNat
        have hz' : 2*(z:ℝ)≤(U:ℝ)+(r:ℝ)-(s:ℝ) := by
          have hh := (show ((2*z:ℕ):ℝ)≤((U+r-s:ℕ):ℝ) from by exact_mod_cast hz)
          push_cast at hh
          simpa [Nat.cast_sub ht] using hh
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        have hzz : (z:ℝ)/U*2 = (2*(z:ℝ))/U := by ring
        rw [hzz]
        have hh := (div_le_div_iff_of_pos_right hUp).mpr hz'
        have heq : ((U:ℝ)+(r:ℝ)-(s:ℝ))/U = 1+(r:ℝ)/U-(s:ℝ)/U := by field_simp
        rw [heq] at hh
        exact hh
      exact le_max_of_le_right (le_min hmin1 (le_min hminr hmins))

theorem roundedA_bound (U r s : ℕ) (hU : 0<U) :
    scaleNat U (roundedA U r s) ≤ anchorLower (scaleNat U r) (scaleNat U s) := by
  have hUp : 0<(U:ℝ) := by exact_mod_cast hU
  have hfirst (h : U+s≤r) : 1+scaleNat U s≤scaleNat U r := by
    unfold scaleNat
    apply (le_div_iff₀ hUp).mpr
    have hh' : (U:ℝ)+(s:ℝ)≤r := by exact_mod_cast h
    linarith [div_mul_cancel₀ (s:ℝ) hUp.ne']
  by_cases h : U+s≤r
  · unfold roundedA anchorLower
    rw [ite_eq_left h,ite_eq_left (hfirst h)]
    simp [scaleNat,hUp.ne']
  · unfold roundedA
    rw [ite_eq_right h]
    by_cases zero : roundedP U r s=0
    · rw [ite_eq_left zero]
      unfold anchorLower
      split
      · simp [scaleNat]
      · split <;> simp [scaleNat]
    · rw [ite_eq_right zero]
      by_cases hr : U≤r
      · rw [ite_eq_left hr]
        have hsecond : 1≤scaleNat U r ∧ scaleNat U s≤1+scaleNat U r := by
          constructor
          · unfold scaleNat
            apply (le_div_iff₀ hUp).mpr
            simpa using (show (U:ℝ)≤(r:ℝ) from by exact_mod_cast hr)
          · have hsr : s≤U+r := by
              by_contra! hs
              apply zero
              unfold roundedP
              rw [ite_eq_right h,show U+r-s=0 by omega,Nat.zero_div,min_eq_right (Nat.zero_le r)]
            unfold scaleNat
            have hs' : (s:ℝ)≤(U:ℝ)+(r:ℝ) := by exact_mod_cast hsr
            apply (div_le_iff₀ hUp).mpr
            linarith [div_mul_cancel₀ (r:ℝ) hUp.ne']
        have hf : scaleNat U (U/2)≤1/2 := by
          have hi : 2*(U/2:ℕ)≤U := by omega
          unfold scaleNat
          apply (div_le_iff₀ hUp).mpr
          have hi' : 2*((U/2:ℕ):ℝ) ≤ (U:ℝ) := by exact_mod_cast hi
          linarith
        unfold anchorLower
        split
        · linarith
        · exact hf
      · rw [ite_eq_right hr]
        unfold anchorLower
        split
        · simp [scaleNat]
        · split <;> simp [scaleNat]

#print axioms roundedP_bound
#print axioms roundedA_bound
end
end ChapterSixVolume
