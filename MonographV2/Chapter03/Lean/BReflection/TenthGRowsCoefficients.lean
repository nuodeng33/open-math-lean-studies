import BReflection.TenthGRowsSection
import BReflection.TenthGRowsDivision
open Polynomial
namespace MultiplicationBudget.BReflection.TenthG
open BRowBridge OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
variable {K : Type} [Field K] [CharZero K]

lemma nfS_coeff7 (w : Input K) : (nfS w).coeff 7=0 := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfS_coeff6 (w : Input K) : (nfS w).coeff 6=(-1:K) * w.x * w.s + ((1:K)/3) * w.g^2 + (-8:K) * w.a * w.x^3 + (-40:K) * w.a * w.d * w.x^2 + (-60:K) * w.a * w.d^2 * w.x + (-40:K) * w.a * w.d^3 + ((100:K)/3) * w.a^3 * w.x^2 + (100:K) * w.a^3 * w.d * w.x + (100:K) * w.a^3 * w.d^2 + (6:K) * w.a^5 * w.x + (12:K) * w.a^5 * w.d + ((-10:K)/3) * w.a^7 := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfS_coeff5 (w : Input K) : (nfS w).coeff 5=(1:K) * w.g * w.u + (-1:K) * w.g * w.x * w.r + ((5:K)/3) * w.g * w.x^2 + (5:K) * w.d * w.g * w.x + (2:K) * w.d^2 * w.g + (-15:K) * w.a^2 * w.g * w.x + (-6:K) * w.a^2 * w.d * w.g + ((-4:K)/3) * w.a^4 * w.g := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfS_coeff3 (w : Input K) : (nfS w).coeff 3=(3:K) * w.a * w.g * w.u + (5:K) * w.a * w.g * w.x * w.r + ((-25:K)/3) * w.a * w.g * w.x^2 + (-25:K) * w.a * w.d * w.g * w.x + (-34:K) * w.a * w.d^2 * w.g + ((-35:K)/3) * w.a^3 * w.g * w.x + ((146:K)/3) * w.a^3 * w.d * w.g := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff11 (w : Input K) : (nfR2 w).coeff 11=(2:K) * w.g * w.s * w.r + ((-1:K)/27) * w.g^3 + ((40:K)/3) * w.a * w.d^3 * w.g + ((-100:K)/3) * w.a^3 * w.d^2 * w.g + (-4:K) * w.a^5 * w.d * w.g + ((10:K)/9) * w.a^7 * w.g := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff10 (w : Input K) : (nfR2 w).coeff 10=(2:K) * w.c * w.s + (1:K) * w.g^2 * w.r^2 + ((-1:K)/3) * w.g^2 * w.t + ((-1:K)/3) * w.d^2 * w.g^2 + (4:K) * w.d^3 * w.s + (-3:K) * w.a * w.s^2 + (40:K) * w.a * w.d^3 * w.t + (-32:K) * w.a * w.d^5 + (1:K) * w.a^2 * w.d * w.g^2 + (-18:K) * w.a^2 * w.d^2 * w.s + (-100:K) * w.a^3 * w.d^2 * w.t + ((1280:K)/3) * w.a^3 * w.d^4 + ((2:K)/9) * w.a^4 * w.g^2 + (-68:K) * w.a^4 * w.d * w.s + (-12:K) * w.a^5 * w.d * w.t + (-568:K) * w.a^5 * w.d^3 + ((16:K)/3) * w.a^6 * w.s + ((10:K)/3) * w.a^7 * w.t + (-162:K) * w.a^7 * w.d^2 + ((1310:K)/27) * w.a^9 * w.d + ((-62:K)/27) * w.a^11 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff9 (w : Input K) : (nfR2 w).coeff 9=(2:K) * w.g * w.c * w.r + (-1:K) * w.g * w.t^2 + (-2:K) * w.d^2 * w.g * w.t + (4:K) * w.d^3 * w.g * w.r + ((7:K)/3) * w.d^4 * w.g + (-4:K) * w.a * w.g * w.s * w.r + ((-2:K)/9) * w.a * w.g^3 + (6:K) * w.a^2 * w.d * w.g * w.t + (-18:K) * w.a^2 * w.d^2 * w.g * w.r + ((-122:K)/3) * w.a^2 * w.d^3 * w.g + ((4:K)/3) * w.a^4 * w.g * w.t + (-68:K) * w.a^4 * w.d * w.g * w.r + ((47:K)/3) * w.a^4 * w.d^2 * w.g + ((16:K)/3) * w.a^6 * w.g * w.r + ((70:K)/9) * w.a^6 * w.d * w.g + ((1:K)/3) * w.a^8 * w.g := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff7 (w : Input K) : (nfR2 w).coeff 7=(-2:K) * w.g * w.t * w.s + ((-1:K)/3) * w.g^3 * w.r + (-4:K) * w.d * w.g * w.s * w.r + ((-2:K)/9) * w.d * w.g^3 + (-2:K) * w.d^2 * w.g * w.s + (-4:K) * w.a * w.g * w.c * w.r + (-6:K) * w.a * w.g * w.t^2 + (28:K) * w.a * w.d^2 * w.g * w.t + (32:K) * w.a * w.d^3 * w.g * w.r + (14:K) * w.a * w.d^4 * w.g + (6:K) * w.a^2 * w.g * w.s * w.r + ((-5:K)/9) * w.a^2 * w.g^3 + (6:K) * w.a^2 * w.d * w.g * w.s + ((-92:K)/3) * w.a^3 * w.d * w.g * w.t + (-64:K) * w.a^3 * w.d^2 * w.g * w.r + ((-436:K)/9) * w.a^3 * w.d^3 * w.g + ((4:K)/3) * w.a^4 * w.g * w.s + (4:K) * w.a^5 * w.g * w.t + (124:K) * w.a^5 * w.d * w.g * w.r + (110:K) * w.a^5 * w.d^2 * w.g + ((-22:K)/3) * w.a^7 * w.g * w.r + ((136:K)/9) * w.a^7 * w.d * w.g + ((-148:K)/81) * w.a^9 * w.g := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff6 (w : Input K) : (nfR2 w).coeff 6=(-3:K) * w.t^2 * w.s + ((-1:K)/3) * w.g^2 * w.c + (-2:K) * w.g^2 * w.t * w.r + (-4:K) * w.d * w.c * w.s + (-2:K) * w.d * w.g^2 * w.r^2 + (-2:K) * w.d * w.g^2 * w.t + (-6:K) * w.d^2 * w.t * w.s + (-2:K) * w.d^2 * w.g^2 * w.r + ((-4:K)/9) * w.d^3 * w.g^2 + (-1:K) * w.d^4 * w.s + (-2:K) * w.a * w.c^2 + (-6:K) * w.a * w.t^3 + (-1:K) * w.a * w.g^2 * w.s + (12:K) * w.a * w.d * w.s^2 + (42:K) * w.a * w.d^2 * w.t^2 + (32:K) * w.a * w.d^3 * w.c + (42:K) * w.a * w.d^4 * w.t + (10:K) * w.a * w.d^6 + (6:K) * w.a^2 * w.c * w.s + (3:K) * w.a^2 * w.g^2 * w.r^2 + (-5:K) * w.a^2 * w.g^2 * w.t + (18:K) * w.a^2 * w.d * w.t * w.s + (6:K) * w.a^2 * w.d * w.g^2 * w.r + (14:K) * w.a^2 * w.d^2 * w.g^2 + (-194:K) * w.a^2 * w.d^3 * w.s + (-3:K) * w.a^3 * w.s^2 + (-46:K) * w.a^3 * w.d * w.t^2 + (-64:K) * w.a^3 * w.d^2 * w.c + ((-436:K)/3) * w.a^3 * w.d^3 * w.t + ((2210:K)/3) * w.a^3 * w.d^5 + (4:K) * w.a^4 * w.t * w.s + ((4:K)/3) * w.a^4 * w.g^2 * w.r + ((-181:K)/9) * w.a^4 * w.d * w.g^2 + (429:K) * w.a^4 * w.d^2 * w.s + (6:K) * w.a^5 * w.t^2 + (124:K) * w.a^5 * w.d * w.c + (330:K) * w.a^5 * w.d^2 * w.t + ((-9898:K)/3) * w.a^5 * w.d^4 + ((29:K)/27) * w.a^6 * w.g^2 + ((-466:K)/3) * w.a^6 * w.d * w.s + ((-22:K)/3) * w.a^7 * w.c + ((136:K)/3) * w.a^7 * w.d * w.t + ((36638:K)/9) * w.a^7 * w.d^3 + (7:K) * w.a^8 * w.s + ((-148:K)/27) * w.a^9 * w.t + ((-16540:K)/9) * w.a^9 * w.d^2 + ((4456:K)/27) * w.a^11 * w.d + ((-328:K)/81) * w.a^13 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff5 (w : Input K) : (nfR2 w).coeff 5=(-1:K) * w.g * w.s^2 + (-2:K) * w.g * w.t * w.c + (-3:K) * w.g * w.t^2 * w.r + (-4:K) * w.d * w.g * w.c * w.r + (-6:K) * w.d * w.g * w.t^2 + (-2:K) * w.d^2 * w.g * w.c + (-6:K) * w.d^2 * w.g * w.t * w.r + ((-8:K)/3) * w.d^3 * w.g * w.t + (-1:K) * w.d^4 * w.g * w.r + ((-2:K)/3) * w.d^5 * w.g + (-6:K) * w.a * w.g * w.t * w.s + (-1:K) * w.a * w.g^3 * w.r + (20:K) * w.a * w.d * w.g * w.s * w.r + ((-2:K)/3) * w.a * w.d * w.g^3 + (34:K) * w.a * w.d^2 * w.g * w.s + (6:K) * w.a^2 * w.g * w.c * w.r + (-15:K) * w.a^2 * w.g * w.t^2 + (6:K) * w.a^2 * w.d * w.g * w.c + (18:K) * w.a^2 * w.d * w.g * w.t * w.r + (84:K) * w.a^2 * w.d^2 * w.g * w.t + (-194:K) * w.a^2 * w.d^3 * w.g * w.r + ((-697:K)/3) * w.a^2 * w.d^4 * w.g + ((-20:K)/3) * w.a^3 * w.g * w.s * w.r + ((-2:K)/3) * w.a^3 * w.g^3 + ((-146:K)/3) * w.a^3 * w.d * w.g * w.s + ((4:K)/3) * w.a^4 * w.g * w.c + (4:K) * w.a^4 * w.g * w.t * w.r + ((-362:K)/3) * w.a^4 * w.d * w.g * w.t + (429:K) * w.a^4 * w.d^2 * w.g * w.r + ((6586:K)/9) * w.a^4 * w.d^3 * w.g + ((58:K)/9) * w.a^6 * w.g * w.t + ((-466:K)/3) * w.a^6 * w.d * w.g * w.r + ((-5387:K)/9) * w.a^6 * w.d^2 * w.g + (7:K) * w.a^8 * w.g * w.r + (10:K) * w.a^8 * w.d * w.g + ((91:K)/81) * w.a^10 * w.g := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff3 (w : Input K) : (nfR2 w).coeff 3=((-4:K)/3) * w.g * w.c * w.s + (-4:K) * w.g * w.t * w.s * w.r + ((-2:K)/3) * w.g^3 * w.r^2 + (-6:K) * w.d * w.g * w.t * w.s + (-1:K) * w.d * w.g^3 * w.r + (6:K) * w.d^2 * w.g * w.s * w.r + ((-1:K)/3) * w.d^2 * w.g^3 + ((14:K)/3) * w.d^3 * w.g * w.s + (-1:K) * w.a * w.g * w.s^2 + (-6:K) * w.a * w.g * w.t * w.c + (-9:K) * w.a * w.g * w.t^2 * w.r + (20:K) * w.a * w.d * w.g * w.c * w.r + (-18:K) * w.a * w.d * w.g * w.t^2 + (34:K) * w.a * w.d^2 * w.g * w.c + (102:K) * w.a * w.d^2 * w.g * w.t * w.r + (112:K) * w.a * w.d^3 * w.g * w.t + (-59:K) * w.a * w.d^4 * w.g * w.r + (-42:K) * w.a * w.d^5 * w.g + (-6:K) * w.a^2 * w.g * w.t * w.s + (-1:K) * w.a^2 * w.g^3 * w.r + (-48:K) * w.a^2 * w.d * w.g * w.s * w.r + ((-2:K)/3) * w.a^2 * w.d * w.g^3 + (-36:K) * w.a^2 * w.d^2 * w.g * w.s + ((-20:K)/3) * w.a^3 * w.g * w.c * w.r + (-18:K) * w.a^3 * w.g * w.t^2 + ((-146:K)/3) * w.a^3 * w.d * w.g * w.c + (-146:K) * w.a^3 * w.d * w.g * w.t * w.r + (-134:K) * w.a^3 * w.d^2 * w.g * w.t + ((1702:K)/3) * w.a^3 * w.d^3 * w.g * w.r + ((1420:K)/3) * w.a^3 * w.d^4 * w.g + (6:K) * w.a^4 * w.g * w.s * w.r + ((-1:K)/3) * w.a^4 * w.g^3 + ((-58:K)/3) * w.a^4 * w.d * w.g * w.s + (-136:K) * w.a^5 * w.d * w.g * w.t + (-995:K) * w.a^5 * w.d^2 * w.g * w.r + (-784:K) * w.a^5 * w.d^3 * w.g + ((38:K)/9) * w.a^6 * w.g * w.s + ((22:K)/3) * w.a^7 * w.g * w.t + ((520:K)/3) * w.a^7 * w.d * w.g * w.r + (38:K) * w.a^7 * w.d^2 * w.g + ((-169:K)/27) * w.a^9 * w.g * w.r + ((1676:K)/27) * w.a^9 * w.d * w.g + ((-10:K)/3) * w.a^11 * w.g := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff8 (w : Input K) : (nfR2 w).coeff 8=(1:K) * w.c^2 + (-1:K) * w.t^3 + ((-1:K)/3) * w.g^2 * w.s + (-3:K) * w.d * w.s^2 + (-3:K) * w.d^2 * w.t^2 + (4:K) * w.d^3 * w.c + (7:K) * w.d^4 * w.t + (1:K) * w.d^6 + (-4:K) * w.a * w.c * w.s + (-2:K) * w.a * w.g^2 * w.r^2 + (-2:K) * w.a * w.g^2 * w.t + ((14:K)/3) * w.a * w.d^2 * w.g^2 + (32:K) * w.a * w.d^3 * w.s + (3:K) * w.a^2 * w.s^2 + (9:K) * w.a^2 * w.d * w.t^2 + (-18:K) * w.a^2 * w.d^2 * w.c + (-122:K) * w.a^2 * w.d^3 * w.t + (-57:K) * w.a^2 * w.d^5 + ((-46:K)/9) * w.a^3 * w.d * w.g^2 + (-64:K) * w.a^3 * w.d^2 * w.s + (2:K) * w.a^4 * w.t^2 + (-68:K) * w.a^4 * w.d * w.c + (47:K) * w.a^4 * w.d^2 * w.t + ((160:K)/3) * w.a^4 * w.d^4 + ((2:K)/3) * w.a^5 * w.g^2 + (124:K) * w.a^5 * w.d * w.s + ((16:K)/3) * w.a^6 * w.c + ((70:K)/3) * w.a^6 * w.d * w.t + ((-1717:K)/9) * w.a^6 * w.d^3 + ((-22:K)/3) * w.a^7 * w.s + (1:K) * w.a^8 * w.t + (1203:K) * w.a^8 * w.d^2 + ((-1333:K)/9) * w.a^10 * w.d + ((358:K)/81) * w.a^12 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff11 (w : Input K) : (nfO w).coeff 11=0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff10 (w : Input K) : (nfO w).coeff 10=0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff9 (w : Input K) : (nfO w).coeff 9=0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff7 (w : Input K) : (nfO w).coeff 7=0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff6 (w : Input K) : (nfO w).coeff 6=(-2:K) * w.a := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff5 (w : Input K) : (nfO w).coeff 5=0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff3 (w : Input K) : (nfO w).coeff 3=0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
def triRows (w : Input K) : Fin 9→K :=
  let q:=rows (X^32) (source w)
  ![q 1,q 3-3*w.a*q 2,q 4,q 5,q 6,q 7,q 8,q 9,q 10]
theorem triRows_zero (w : Input K) (h : ∀ i,rows (X^32) (source w) i=0) : ∀ i,triRows w i=0 := by
  intro i; fin_cases i <;> simp [triRows,h]
theorem actual_row0_zero (w : Input K) : rows (X^32) (source w) 0=0 := by
  change (secS (X^32) (source w)).coeff 7=0
  rw [nf_actualS,nfS_coeff7]
theorem actual_row2_u_linear (w : Input K) : rows (X^32) (source w) 2=
    w.g*(w.u-4/3*w.a^4-6*w.a^2*w.d-15*w.a^2*w.x+2*w.d^2+5*w.d*w.x+5/3*w.x^2-w.x*w.r) := by
  change (secS (X^32) (source w)).coeff 5=_
  rw [nf_actualS,nfS_coeff5]
  ring
lemma triRows_exact0 (w : Input K) : triRows w 0=gfactor w.g 0*nrows (scaled w) 0 := by
  change (secS (X^32) (source w)).coeff 6=(1:K)*nrow0 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow0,scaled] <;> ring
lemma triRows_exact1 (w : Input K) : triRows w 1=gfactor w.g 1*nrows (scaled w) 1 := by
  change ((secS (X^32) (source w)).coeff 3)-3*w.a*((secS (X^32) (source w)).coeff 5)=w.g*nrow1 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow1,scaled] <;> ring
lemma triRows_exact2 (w : Input K) : triRows w 2=gfactor w.g 2*nrows (scaled w) 2 := by
  change (secRsub (X^32) (source w)).coeff 11=w.g*nrow2 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow2,scaled] <;> ring
lemma triRows_exact3 (w : Input K) : triRows w 3=gfactor w.g 3*nrows (scaled w) 3 := by
  change (secRsub (X^32) (source w)).coeff 10=(1:K)*nrow3 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow3,scaled] <;> ring
lemma triRows_exact4 (w : Input K) : triRows w 4=gfactor w.g 4*nrows (scaled w) 4 := by
  change (secRsub (X^32) (source w)).coeff 9=w.g*nrow4 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow4,scaled] <;> ring
lemma triRows_exact5 (w : Input K) : triRows w 5=gfactor w.g 5*nrows (scaled w) 5 := by
  change (secRsub (X^32) (source w)).coeff 7=w.g*nrow5 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow5,scaled] <;> ring
lemma triRows_exact6 (w : Input K) : triRows w 6=gfactor w.g 6*nrows (scaled w) 6 := by
  change (secRsub (X^32) (source w)).coeff 6=(1:K)*nrow6 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow6,scaled] <;> ring
lemma triRows_exact7 (w : Input K) : triRows w 7=gfactor w.g 7*nrows (scaled w) 7 := by
  change (secRsub (X^32) (source w)).coeff 5=w.g*nrow7 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow7,scaled] <;> ring
lemma triRows_exact8 (w : Input K) : triRows w 8=gfactor w.g 8*nrows (scaled w) 8 := by
  change (secRsub (X^32) (source w)).coeff 3=w.g*nrow8 (scaled w)
  simp only [nf_actualS,nf_actualR,coeff_sub,coeff_C_mul,nfS_coeff7,nfS_coeff6,nfS_coeff5,nfS_coeff3,nfR2_coeff11,nfR2_coeff10,nfR2_coeff9,nfR2_coeff7,nfR2_coeff6,nfR2_coeff5,nfR2_coeff3,nfR2_coeff8,nfO_coeff11,nfO_coeff10,nfO_coeff9,nfO_coeff7,nfO_coeff6,nfO_coeff5,nfO_coeff3,nrow8,scaled] <;> ring
theorem triRows_exact (w : Input K) (j : Fin 9) : triRows w j=gfactor w.g j*nrows (scaled w) j := by
  fin_cases j
  · exact triRows_exact0 w
  · exact triRows_exact1 w
  · exact triRows_exact2 w
  · exact triRows_exact3 w
  · exact triRows_exact4 w
  · exact triRows_exact5 w
  · exact triRows_exact6 w
  · exact triRows_exact7 w
  · exact triRows_exact8 w
theorem actual_tenthg_rows_zero (w : Input K) (hg : w.g≠0) (h : ∀ i,rows (X^32) (source w) i=0) : ∀ j,nrows (scaled w) j=0 := by
  intro j
  have he:=triRows_exact w j
  rw [triRows_zero w h j] at he
  have hf : gfactor w.g j≠0:=by fin_cases j <;> simp [gfactor,hg]
  exact (mul_eq_zero.mp he.symm).resolve_left hf
#print axioms actual_row0_zero
#print axioms actual_row2_u_linear
#print axioms triRows_exact
#print axioms actual_tenthg_rows_zero
end
end MultiplicationBudget.BReflection.TenthG
