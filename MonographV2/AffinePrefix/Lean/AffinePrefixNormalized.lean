import AffinePrefixArm
namespace StructureCompetition.PrefixFamilies
open Polynomial MF25.PrefixTwenty.Arm
open scoped Polynomial
noncomputable section
def normRows (H : ℝ[X]) (k : ℕ) : ℝ := H.coeff k / armZ H^(12-k)
def normY (h : ℕ→ℝ) := (h 10-1)/2
def normL (h : ℕ→ℝ) := (h 9-2*normY h)/2
def normB (h : ℕ→ℝ) := (h 8-(normY h)^2-2*normL h)/2
def normC (h : ℕ→ℝ) := (h 7-2*normB h-2*normY h*normL h)/2
def normJ6 (h : ℕ→ℝ) := h 6-2*normC h-2*normY h*normB h-(normL h)^2
def normE5 (h : ℕ→ℝ) := h 5-2*normC h*normY h-2*normB h*normL h-normJ6 h
def normE4 (h : ℕ→ℝ) := h 4-2*normC h*normL h-(normB h)^2-normJ6 h*normY h
def normE3 (h : ℕ→ℝ) := h 3-2*normC h*normB h-normJ6 h*normL h
theorem normalize_Y (H : ℝ[X]) (hz : armZ H≠0) :
    armY H/(armZ H)^2 = normY (normRows H) := by
  simp only [armY,normY,normRows,show 12-10=2 by decide]
  field_simp
theorem normalize_L (H : ℝ[X]) (hz : armZ H≠0) :
    armL H/(armZ H)^3 = normL (normRows H) := by
  rw [normL,←normalize_Y H hz]
  simp only [armL,normRows,show 12-9=3 by decide]
  field_simp
theorem normalize_B (H : ℝ[X]) (hz : armZ H≠0) :
    armB H/(armZ H)^4 = normB (normRows H) := by
  rw [normB,←normalize_Y H hz,←normalize_L H hz]
  simp only [armB,normRows,show 12-8=4 by decide]
  field_simp
theorem normalize_C (H : ℝ[X]) (hz : armZ H≠0) :
    armC H/(armZ H)^5 = normC (normRows H) := by
  rw [normC,←normalize_B H hz,←normalize_Y H hz,←normalize_L H hz]
  simp only [armC,normRows,show 12-7=5 by decide]
  field_simp
theorem normalize_J6 (H : ℝ[X]) (hz : armZ H≠0) :
    (upperRemainder H).coeff 6/(armZ H)^6 = normJ6 (normRows H) := by
  rw [normJ6,←normalize_C H hz,←normalize_Y H hz,←normalize_B H hz,←normalize_L H hz]
  simp only [upperRemainder,coeff_sub,upperArm,sq6,normRows,show 12-6=6 by decide]
  field_simp
  ring
theorem normalize_E5 (H : ℝ[X]) (hz : armZ H≠0) :
    (lowerRemainder H).coeff 5/(armZ H)^7 = normE5 (normRows H) := by
  rw [normE5,←normalize_C H hz,←normalize_Y H hz,←normalize_B H hz,
    ←normalize_L H hz,←normalize_J6 H hz]
  simp only [lowerRemainder,coeff_sub,coeff_C_mul,upperRemainder,upperArm,sq5,normRows,
    show 12-5=7 by decide]
  simp only [arm,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num
  field_simp
  ring
theorem normalize_E4 (H : ℝ[X]) (hz : armZ H≠0) :
    (lowerRemainder H).coeff 4/(armZ H)^8 = normE4 (normRows H) := by
  rw [normE4,←normalize_C H hz,←normalize_L H hz,←normalize_B H hz,
    ←normalize_J6 H hz,←normalize_Y H hz]
  simp only [lowerRemainder,coeff_sub,coeff_C_mul,upperRemainder,upperArm,sq4,normRows,
    show 12-4=8 by decide]
  simp only [arm,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num
  field_simp
  ring
theorem normalize_E3 (H : ℝ[X]) (hz : armZ H≠0) :
    (lowerRemainder H).coeff 3/(armZ H)^9 = normE3 (normRows H) := by
  rw [normE3,←normalize_C H hz,←normalize_B H hz,←normalize_J6 H hz,←normalize_L H hz]
  simp only [lowerRemainder,coeff_sub,coeff_C_mul,upperRemainder,upperArm,sq3,normRows,
    show 12-3=9 by decide]
  simp only [arm,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num
  field_simp
theorem normalize_reference :
    normY (fun _=>0) = -1/2 ∧ normL (fun _=>0) = 1/2 ∧
    normB (fun _=>0) = -5/8 ∧ normC (fun _=>0) = 7/8 ∧
    normE5 (fun _=>0) = 33/8 ∧ normE4 (fun _=>0) = -165/64 ∧
    normE3 (fun _=>0)=77/32 := by
  norm_num [normY,normL,normB,normC,normE5,normE4,normE3,normJ6]
#print axioms normalize_E5
#print axioms normalize_E4
#print axioms normalize_E3
#print axioms normalize_reference
end
end StructureCompetition.PrefixFamilies
