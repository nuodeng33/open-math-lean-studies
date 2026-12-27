import BReflection.NinthRowsSection
import BReflection.NinthRowsDivision
open Polynomial
namespace MultiplicationBudget.BReflection.Ninth
open BRowBridge OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [CharZero K]
lemma nfS_coeff7 (w : Input K) : (nfS w).coeff 7 = ((2:K)/3) * w.b * w.f * w.v + (-20:K) * w.b^3 * w.x + (-40:K) * w.b^3 * w.d := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfS_coeff6 (w : Input K) : (nfS w).coeff 6 = (-1:K) * w.x * w.s + (1:K) * w.f * w.u + ((5:K)/3) * w.f * w.x^2 + (5:K) * w.d * w.f * w.x + (2:K) * w.d^2 * w.f + (-20:K) * w.b^2 * w.x^2 + ((1:K)/3) * w.b^2 * w.v^2 + (-60:K) * w.b^2 * w.d * w.x + (-60:K) * w.b^2 * w.d^2 := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfS_coeff5 (w : Input K) : (nfS w).coeff 5 = (-1:K) * w.b * w.x * w.r + (-8:K) * w.b * w.x^3 + (1:K) * w.b * w.v * w.u + ((5:K)/3) * w.b * w.v * w.x^2 + ((5:K)/3) * w.b * w.f^2 + (-40:K) * w.b * w.d * w.x^2 + (5:K) * w.b * w.d * w.v * w.x + (-60:K) * w.b * w.d^2 * w.x + (2:K) * w.b * w.d^2 * w.v + (-40:K) * w.b * w.d^3 + ((-40:K)/3) * w.b^3 * w.f + (22:K) * w.b^5 := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfS_coeff3 (w : Input K) : (nfS w).coeff 3 = (5:K) * w.b * w.x * w.s + (3:K) * w.b * w.f * w.u + ((-25:K)/3) * w.b * w.f * w.x^2 + ((4:K)/3) * w.b * w.f * w.v * w.x + (-25:K) * w.b * w.d * w.f * w.x + (2:K) * w.b * w.d * w.f * w.v + (-34:K) * w.b * w.d^2 * w.f + (-20:K) * w.b^3 * w.u + (100:K) * w.b^3 * w.x^2 + (-20:K) * w.b^3 * w.v * w.x + (1:K) * w.b^3 * w.v^2 + (300:K) * w.b^3 * w.d * w.x + (-40:K) * w.b^3 * w.d * w.v + (380:K) * w.b^3 * w.d^2 := by
  simp only [nfS,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff11 (w : Input K) : (nfR2 w).coeff 11 = (2:K) * w.b * w.s * w.r + ((-2:K)/3) * w.b * w.f * w.v * w.t + ((-5:K)/27) * w.b * w.f^3 + ((-2:K)/3) * w.b * w.d^2 * w.f * w.v + ((40:K)/3) * w.b * w.d^3 * w.f + ((-1:K)/27) * w.b^3 * w.v^3 + ((20:K)/9) * w.b^3 * w.f^2 + (40:K) * w.b^3 * w.d * w.t + (20:K) * w.b^3 * w.d^2 * w.v + (-200:K) * w.b^3 * w.d^3 + ((-22:K)/3) * w.b^5 * w.f + (4:K) * w.b^7 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff10 (w : Input K) : (nfR2 w).coeff 10 = (2:K) * w.c * w.s + (-1:K) * w.f * w.t^2 + ((-1:K)/3) * w.f^2 * w.s + ((-5:K)/27) * w.d * w.f^3 + (-2:K) * w.d^2 * w.f * w.t + (4:K) * w.d^3 * w.s + ((7:K)/3) * w.d^4 * w.f + (1:K) * w.b^2 * w.r^2 + ((-1:K)/3) * w.b^2 * w.v^2 * w.t + ((-5:K)/9) * w.b^2 * w.f^2 * w.v + ((20:K)/3) * w.b^2 * w.d * w.f^2 + (60:K) * w.b^2 * w.d^2 * w.t + ((-1:K)/3) * w.b^2 * w.d^2 * w.v^2 + ((40:K)/3) * w.b^2 * w.d^3 * w.v + (-120:K) * w.b^2 * w.d^4 + (10:K) * w.b^4 * w.s + ((40:K)/9) * w.b^4 * w.f * w.v + ((-110:K)/3) * w.b^4 * w.d * w.f + ((-22:K)/3) * w.b^6 * w.v + (28:K) * w.b^6 * w.d := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff9 (w : Input K) : (nfR2 w).coeff 9 = (-3:K) * w.b * w.s^2 + (2:K) * w.b * w.c * w.r + (-1:K) * w.b * w.v * w.t^2 + ((-2:K)/3) * w.b * w.f * w.v * w.s + ((-1:K)/3) * w.b * w.f^2 * w.r + ((-5:K)/3) * w.b * w.f^2 * w.t + ((-5:K)/9) * w.b * w.d * w.f^2 * w.v + (-2:K) * w.b * w.d^2 * w.v * w.t + (5:K) * w.b * w.d^2 * w.f^2 + (4:K) * w.b * w.d^3 * w.r + (40:K) * w.b * w.d^3 * w.t + ((7:K)/3) * w.b * w.d^4 * w.v + (-32:K) * w.b * w.d^5 + ((40:K)/3) * w.b^3 * w.f * w.t + ((-5:K)/9) * w.b^3 * w.f * w.v^2 + (40:K) * w.b^3 * w.d * w.s + ((40:K)/3) * w.b^3 * w.d * w.f * w.v + (-60:K) * w.b^3 * w.d^2 * w.f + (10:K) * w.b^5 * w.r + (-22:K) * w.b^5 * w.t + ((20:K)/9) * w.b^5 * w.v^2 + ((-110:K)/3) * w.b^5 * w.d * w.v + (62:K) * w.b^5 * w.d^2 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff7 (w : Input K) : (nfR2 w).coeff 7 = (-4:K) * w.b * w.c * w.s + (-2:K) * w.b * w.v * w.t * w.s + (-2:K) * w.b * w.f * w.t * w.r + (-6:K) * w.b * w.f * w.t^2 + ((-2:K)/3) * w.b * w.f * w.v * w.c + (-1:K) * w.b * w.f^2 * w.s + ((4:K)/81) * w.b * w.f^3 * w.v + (-4:K) * w.b * w.d * w.s * w.r + (-4:K) * w.b * w.d * w.f * w.v * w.t + ((-20:K)/27) * w.b * w.d * w.f^3 + (-2:K) * w.b * w.d^2 * w.v * w.s + (-2:K) * w.b * w.d^2 * w.f * w.r + (28:K) * w.b * w.d^2 * w.f * w.t + (32:K) * w.b * w.d^3 * w.s + ((-8:K)/9) * w.b * w.d^3 * w.f * w.v + (14:K) * w.b * w.d^4 * w.f + (-2:K) * w.b^3 * w.r^2 + (20:K) * w.b^3 * w.t^2 + ((-1:K)/3) * w.b^3 * w.v^2 * w.r + (-2:K) * w.b^3 * w.v^2 * w.t + ((40:K)/3) * w.b^3 * w.f * w.s + ((-10:K)/9) * w.b^3 * w.f^2 * w.v + (40:K) * w.b^3 * w.d * w.c + (40:K) * w.b^3 * w.d * w.v * w.t + ((-2:K)/9) * w.b^3 * w.d * w.v^3 + ((200:K)/9) * w.b^3 * w.d * w.f^2 + (60:K) * w.b^3 * w.d^2 * w.r + (-80:K) * w.b^3 * w.d^2 * w.t + ((14:K)/3) * w.b^3 * w.d^2 * w.v^2 + (-300:K) * w.b^3 * w.d^4 + (-42:K) * w.b^5 * w.s + ((100:K)/9) * w.b^5 * w.f * w.v + (-208:K) * w.b^5 * w.d * w.f + ((-104:K)/3) * w.b^7 * w.v + (584:K) * w.b^7 * w.d := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff6 (w : Input K) : (nfR2 w).coeff 6 = (-3:K) * w.t^2 * w.s + (-1:K) * w.f * w.s^2 + (-2:K) * w.f * w.t * w.c + ((4:K)/27) * w.f^3 * w.t + (-4:K) * w.d * w.c * w.s + (-6:K) * w.d * w.f * w.t^2 + (-1:K) * w.d * w.f^2 * w.s + (-6:K) * w.d^2 * w.t * w.s + (-2:K) * w.d^2 * w.f * w.c + ((-2:K)/9) * w.d^2 * w.f^3 + ((-8:K)/3) * w.d^3 * w.f * w.t + (-1:K) * w.d^4 * w.s + ((-2:K)/3) * w.d^5 * w.f + (6:K) * w.b^2 * w.s^2 + (-4:K) * w.b^2 * w.c * w.r + (-2:K) * w.b^2 * w.v * w.t * w.r + (-6:K) * w.b^2 * w.v * w.t^2 + ((-1:K)/3) * w.b^2 * w.v^2 * w.c + (-2:K) * w.b^2 * w.f * w.v * w.s + (-1:K) * w.b^2 * w.f^2 * w.r + ((-10:K)/3) * w.b^2 * w.f^2 * w.t + ((2:K)/27) * w.b^2 * w.f^2 * w.v^2 + (-2:K) * w.b^2 * w.d * w.r^2 + (60:K) * w.b^2 * w.d * w.t^2 + (-2:K) * w.b^2 * w.d * w.v^2 * w.t + (40:K) * w.b^2 * w.d * w.f * w.s + ((-20:K)/9) * w.b^2 * w.d * w.f^2 * w.v + (60:K) * w.b^2 * w.d^2 * w.c + (-2:K) * w.b^2 * w.d^2 * w.v * w.r + (28:K) * w.b^2 * w.d^2 * w.v * w.t + (30:K) * w.b^2 * w.d^2 * w.f^2 + (32:K) * w.b^2 * w.d^3 * w.r + ((-4:K)/9) * w.b^2 * w.d^3 * w.v^2 + (14:K) * w.b^2 * w.d^4 * w.v + (-108:K) * w.b^2 * w.d^5 + ((40:K)/3) * w.b^4 * w.v * w.s + ((40:K)/3) * w.b^4 * w.f * w.r + ((100:K)/3) * w.b^4 * w.f * w.t + ((-10:K)/9) * w.b^4 * w.f * w.v^2 + (-210:K) * w.b^4 * w.d * w.s + ((400:K)/9) * w.b^4 * w.d * w.f * w.v + ((-1460:K)/3) * w.b^4 * w.d^2 * w.f + (-42:K) * w.b^6 * w.r + (-104:K) * w.b^6 * w.t + ((50:K)/9) * w.b^6 * w.v^2 + (-208:K) * w.b^6 * w.d * w.v + (1940:K) * w.b^6 * w.d^2 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff5 (w : Input K) : (nfR2 w).coeff 5 = (-2:K) * w.b * w.c^2 + (-3:K) * w.b * w.t^2 * w.r + (-6:K) * w.b * w.t^3 + (-1:K) * w.b * w.v * w.s^2 + (-2:K) * w.b * w.v * w.t * w.c + ((-4:K)/3) * w.b * w.f * w.s * w.r + (-6:K) * w.b * w.f * w.t * w.s + (-1:K) * w.b * w.f^2 * w.c + ((2:K)/9) * w.b * w.f^2 * w.v * w.t + ((1:K)/27) * w.b * w.f^4 + (12:K) * w.b * w.d * w.s^2 + (-4:K) * w.b * w.d * w.c * w.r + (-6:K) * w.b * w.d * w.v * w.t^2 + (-2:K) * w.b * w.d * w.f * w.v * w.s + (-1:K) * w.b * w.d * w.f^2 * w.r + ((-20:K)/3) * w.b * w.d * w.f^2 * w.t + (-6:K) * w.b * w.d^2 * w.t * w.r + (42:K) * w.b * w.d^2 * w.t^2 + (-2:K) * w.b * w.d^2 * w.v * w.c + (34:K) * w.b * w.d^2 * w.f * w.s + ((-8:K)/9) * w.b * w.d^2 * w.f^2 * w.v + (32:K) * w.b * w.d^3 * w.c + ((-8:K)/3) * w.b * w.d^3 * w.v * w.t + (18:K) * w.b * w.d^3 * w.f^2 + (-1:K) * w.b * w.d^4 * w.r + (42:K) * w.b * w.d^4 * w.t + ((-2:K)/3) * w.b * w.d^5 * w.v + (10:K) * w.b * w.d^6 + (10:K) * w.b^3 * w.s * w.r + (40:K) * w.b^3 * w.t * w.s + (-1:K) * w.b^3 * w.v^2 * w.s + ((40:K)/3) * w.b^3 * w.f * w.c + (-2:K) * w.b^3 * w.f * w.v * w.r + (-6:K) * w.b^3 * w.f * w.v * w.t + ((1:K)/27) * w.b^3 * w.f * w.v^3 + ((-5:K)/27) * w.b^3 * w.f^3 + (40:K) * w.b^3 * w.d * w.v * w.s + (40:K) * w.b^3 * w.d * w.f * w.r + ((440:K)/3) * w.b^3 * w.d * w.f * w.t + ((-20:K)/9) * w.b^3 * w.d * w.f * w.v^2 + (-380:K) * w.b^3 * w.d^2 * w.s + ((202:K)/3) * w.b^3 * w.d^2 * w.f * w.v + ((-1840:K)/3) * w.b^3 * w.d^3 * w.f + (-42:K) * w.b^5 * w.c + ((40:K)/3) * w.b^5 * w.v * w.r + ((100:K)/3) * w.b^5 * w.v * w.t + ((-1:K)/3) * w.b^5 * w.v^3 + ((-10:K)/3) * w.b^5 * w.f^2 + (-210:K) * w.b^5 * w.d * w.r + (-664:K) * w.b^5 * w.d * w.t + ((200:K)/9) * w.b^5 * w.d * w.v^2 + ((-1520:K)/3) * w.b^5 * w.d^2 * w.v + (3580:K) * w.b^5 * w.d^3 + ((86:K)/3) * w.b^7 * w.f + (-60:K) * w.b^9 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff3 (w : Input K) : (nfR2 w).coeff 3 = (-4:K) * w.b * w.t * w.s * w.r + (-9:K) * w.b * w.t^2 * w.s + ((-4:K)/3) * w.b * w.v * w.c * w.s + (-1:K) * w.b * w.f * w.s^2 + ((-4:K)/3) * w.b * w.f * w.c * w.r + (-6:K) * w.b * w.f * w.t * w.c + ((1:K)/9) * w.b * w.f^2 * w.v * w.s + ((1:K)/27) * w.b * w.f^3 * w.r + ((4:K)/9) * w.b * w.f^3 * w.t + (20:K) * w.b * w.d * w.c * w.s + (-6:K) * w.b * w.d * w.v * w.t * w.s + (-6:K) * w.b * w.d * w.f * w.t * w.r + (-18:K) * w.b * w.d * w.f * w.t^2 + (-2:K) * w.b * w.d * w.f * w.v * w.c + ((4:K)/27) * w.b * w.d * w.f^3 * w.v + (6:K) * w.b * w.d^2 * w.s * w.r + (102:K) * w.b * w.d^2 * w.t * w.s + (34:K) * w.b * w.d^2 * w.f * w.c + (-6:K) * w.b * w.d^2 * w.f * w.v * w.t + ((-1:K)/9) * w.b * w.d^2 * w.f^3 + ((14:K)/3) * w.b * w.d^3 * w.v * w.s + ((14:K)/3) * w.b * w.d^3 * w.f * w.r + (112:K) * w.b * w.d^3 * w.f * w.t + (-59:K) * w.b * w.d^4 * w.s + ((10:K)/3) * w.b * w.d^4 * w.f * w.v + (-42:K) * w.b * w.d^5 * w.f + (5:K) * w.b^3 * w.s^2 + (10:K) * w.b^3 * w.c * w.r + (40:K) * w.b^3 * w.t * w.c + ((-2:K)/3) * w.b^3 * w.v * w.r^2 + (-6:K) * w.b^3 * w.v * w.t * w.r + (-9:K) * w.b^3 * w.v * w.t^2 + (-1:K) * w.b^3 * w.v^2 * w.c + ((-5:K)/3) * w.b^3 * w.f^2 * w.t + ((2:K)/9) * w.b^3 * w.f^2 * w.v^2 + (10:K) * w.b^3 * w.d * w.r^2 + (120:K) * w.b^3 * w.d * w.t * w.r + (240:K) * w.b^3 * w.d * w.t^2 + (40:K) * w.b^3 * w.d * w.v * w.c + (-1:K) * w.b^3 * w.d * w.v^2 * w.r + (-6:K) * w.b^3 * w.d * w.v^2 * w.t + ((-40:K)/3) * w.b^3 * w.d * w.f * w.s + ((-5:K)/3) * w.b^3 * w.d * w.f^2 * w.v + (-380:K) * w.b^3 * w.d^2 * w.c + (34:K) * w.b^3 * w.d^2 * w.v * w.r + (222:K) * w.b^3 * w.d^2 * w.v * w.t + ((-1:K)/3) * w.b^3 * w.d^2 * w.v^3 + (-35:K) * w.b^3 * w.d^2 * w.f^2 + (-280:K) * w.b^3 * w.d^3 * w.r + (-1960:K) * w.b^3 * w.d^3 * w.t + ((56:K)/3) * w.b^3 * w.d^3 * w.v^2 + (-319:K) * w.b^3 * w.d^4 * w.v + (1720:K) * w.b^3 * w.d^5 + ((-10:K)/3) * w.b^5 * w.v * w.s + ((-10:K)/3) * w.b^5 * w.f * w.r + (-20:K) * w.b^5 * w.f * w.t + ((-5:K)/9) * w.b^5 * w.f * w.v^2 + (72:K) * w.b^5 * w.d * w.s + ((-100:K)/3) * w.b^5 * w.d * w.f * w.v + (582:K) * w.b^5 * w.d^2 * w.f + (12:K) * w.b^7 * w.r + (86:K) * w.b^7 * w.t + ((-10:K)/3) * w.b^7 * w.v^2 + ((602:K)/3) * w.b^7 * w.d * w.v + (-2074:K) * w.b^7 * w.d^2 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfR2_coeff8 (w : Input K) : (nfR2 w).coeff 8 = (1:K) * w.c^2 + (-1:K) * w.t^3 + (-2:K) * w.f * w.t * w.s + ((-1:K)/3) * w.f^2 * w.c + ((1:K)/81) * w.f^4 + (-3:K) * w.d * w.s^2 + ((-5:K)/3) * w.d * w.f^2 * w.t + (-3:K) * w.d^2 * w.t^2 + (-2:K) * w.d^2 * w.f * w.s + (4:K) * w.d^3 * w.c + ((-1:K)/9) * w.d^3 * w.f^2 + (7:K) * w.d^4 * w.t + (1:K) * w.d^6 + (-4:K) * w.b^2 * w.s * w.r + ((-1:K)/3) * w.b^2 * w.v^2 * w.s + ((-2:K)/3) * w.b^2 * w.f * w.v * w.r + (-4:K) * w.b^2 * w.f * w.v * w.t + ((-10:K)/27) * w.b^2 * w.f^3 + (40:K) * w.b^2 * w.d * w.f * w.t + ((-5:K)/9) * w.b^2 * w.d * w.f * w.v^2 + (60:K) * w.b^2 * w.d^2 * w.s + ((28:K)/3) * w.b^2 * w.d^2 * w.f * w.v + (-20:K) * w.b^2 * w.d^3 * w.f + (10:K) * w.b^4 * w.c + ((40:K)/3) * w.b^4 * w.v * w.t + ((-2:K)/9) * w.b^4 * w.v^3 + ((50:K)/9) * w.b^4 * w.f^2 + (40:K) * w.b^4 * w.d * w.r + (-70:K) * w.b^4 * w.d * w.t + ((20:K)/3) * w.b^4 * w.d * w.v^2 + (-40:K) * w.b^4 * w.d^2 * w.v + (-150:K) * w.b^4 * w.d^3 + ((-104:K)/3) * w.b^6 * w.f + (73:K) * w.b^8 := by
  simp only [nfR2,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff11 (w : Input K) : (nfO w).coeff 11 = 0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff10 (w : Input K) : (nfO w).coeff 10 = 0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff9 (w : Input K) : (nfO w).coeff 9 = 0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff7 (w : Input K) : (nfO w).coeff 7 = 0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff6 (w : Input K) : (nfO w).coeff 6 = 0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff5 (w : Input K) : (nfO w).coeff 5 = (-2:K) * w.b := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
lemma nfO_coeff3 (w : Input K) : (nfO w).coeff 3 = 0 := by
  simp only [nfO,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
def triRows (w : Input K) : Fin 11→K :=
  let q:=rows (X^32) (source w)
  ![q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7+2*w.b*q 5+2*w.d*q 4+w.c*q 0,q 8,q 9,q 10-3*w.b*q 8]
theorem triRows_zero (w : Input K) (h : ∀ i,rows (X^32) (source w) i=0) : ∀ i,triRows w i=0 := by
  intro i; fin_cases i <;> simp [triRows,h]
lemma triRows_exact0 (w : Input K) : triRows w 0 = bfactor w.b 0*nrows (scaled w) 0 := by
  change (secS (X^32) (source w)).coeff 7 = w.b*nrow0 (scaled w)
  simp only [nf_actualS,nfS_coeff7,nrow0,scaled]; ring
lemma triRows_exact1 (w : Input K) : triRows w 1 = bfactor w.b 1*nrows (scaled w) 1 := by
  change (secS (X^32) (source w)).coeff 6 = (1:K)*nrow1 (scaled w)
  simp only [nf_actualS,nfS_coeff6,nrow1,scaled]; ring
lemma triRows_exact2 (w : Input K) : triRows w 2 = bfactor w.b 2*nrows (scaled w) 2 := by
  change (secS (X^32) (source w)).coeff 5 = w.b*nrow2 (scaled w)
  simp only [nf_actualS,nfS_coeff5,nrow2,scaled]; ring
lemma triRows_exact3 (w : Input K) : triRows w 3 = bfactor w.b 3*nrows (scaled w) 3 := by
  change (secS (X^32) (source w)).coeff 3 = w.b*nrow3 (scaled w)
  simp only [nf_actualS,nfS_coeff3,nrow3,scaled]; ring
lemma triRows_exact4 (w : Input K) : triRows w 4 = bfactor w.b 4*nrows (scaled w) 4 := by
  change (secRsub (X^32) (source w)).coeff 11 = w.b*nrow4 (scaled w)
  simp only [nf_actualR,coeff_sub,coeff_C_mul,nfR2_coeff8,nfR2_coeff11,nfO_coeff11,nrow4,scaled]; ring
lemma triRows_exact5 (w : Input K) : triRows w 5 = bfactor w.b 5*nrows (scaled w) 5 := by
  change (secRsub (X^32) (source w)).coeff 10 = (1:K)*nrow5 (scaled w)
  simp only [nf_actualR,coeff_sub,coeff_C_mul,nfR2_coeff8,nfR2_coeff10,nfO_coeff10,nrow5,scaled]; ring
lemma triRows_exact6 (w : Input K) : triRows w 6 = bfactor w.b 6*nrows (scaled w) 6 := by
  change (secRsub (X^32) (source w)).coeff 9 = w.b*nrow6 (scaled w)
  simp only [nf_actualR,coeff_sub,coeff_C_mul,nfR2_coeff8,nfR2_coeff9,nfO_coeff9,nrow6,scaled]; ring
lemma triRows_exact7 (w : Input K) : triRows w 7 = bfactor w.b 7*nrows (scaled w) 7 := by
  change ((secRsub (X^32) (source w)).coeff 7)+2*w.b*((secRsub (X^32) (source w)).coeff 10)+2*w.d*((secRsub (X^32) (source w)).coeff 11)+w.c*((secS (X^32) (source w)).coeff 7) = w.b*nrow7 (scaled w)
  simp only [nf_actualR,coeff_sub,coeff_C_mul,nfR2_coeff8,nfR2_coeff7,nfR2_coeff10,nfR2_coeff11,nfO_coeff7,nfO_coeff10,nfO_coeff11,nf_actualS,nfS_coeff7,nrow7,scaled]; ring
lemma triRows_exact8 (w : Input K) : triRows w 8 = bfactor w.b 8*nrows (scaled w) 8 := by
  change (secRsub (X^32) (source w)).coeff 6 = (1:K)*nrow8 (scaled w)
  simp only [nf_actualR,coeff_sub,coeff_C_mul,nfR2_coeff8,nfR2_coeff6,nfO_coeff6,nrow8,scaled]; ring
lemma triRows_exact9 (w : Input K) : triRows w 9 = bfactor w.b 9*nrows (scaled w) 9 := by
  change (secRsub (X^32) (source w)).coeff 5 = w.b*nrow9 (scaled w)
  simp only [nf_actualR,coeff_sub,coeff_C_mul,nfR2_coeff8,nfR2_coeff5,nfO_coeff5,nrow9,scaled]; ring
lemma triRows_exact10 (w : Input K) : triRows w 10 = bfactor w.b 10*nrows (scaled w) 10 := by
  change ((secRsub (X^32) (source w)).coeff 3)-3*w.b*((secRsub (X^32) (source w)).coeff 6) = w.b*nrow10 (scaled w)
  simp only [nf_actualR,coeff_sub,coeff_C_mul,nfR2_coeff8,nfR2_coeff3,nfR2_coeff6,nfO_coeff3,nfO_coeff6,nrow10,scaled]; ring
theorem triRows_exact (w : Input K) (j : Fin 11) : triRows w j=bfactor w.b j*nrows (scaled w) j := by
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
  · exact triRows_exact9 w
  · exact triRows_exact10 w
theorem actual_ninth_rows_zero (w : Input K) (hb : w.b≠0) (h : ∀ i,rows (X^32) (source w) i=0) : ∀ j,nrows (scaled w) j=0 := by
  intro j
  have he := triRows_exact w j
  rw [triRows_zero w h j] at he
  have hf : bfactor w.b j≠0 := by fin_cases j <;> simp [bfactor,hb]
  exact (mul_eq_zero.mp he.symm).resolve_left hf
#print axioms triRows_exact
#print axioms actual_ninth_rows_zero
end
end MultiplicationBudget.BReflection.Ninth
