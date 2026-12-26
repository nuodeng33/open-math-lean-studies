module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Chapter 3, Section 3.7. Exact identities for the degree-six specialization. -/
@[expose] public section
namespace MultiplicationBudget.Ch3Shift
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {A : Type*} [CommRing A]

def primitivePart (x : A) := 672*x^6 - 84*x^5 + 458*x^4 + 1340*x^3 + 803*x^2 + 372*x + 416

def published (x : A) := 1344*x^6 - 168*x^5 + 916*x^4 + 2680*x^3 + 1606*x^2 + 744*x + 832

theorem twice (x : A) : published x = 2 * primitivePart x := by
  unfold published primitivePart
  ring

theorem corrected_sum (A₀ C₀ f x s J a b r u : A) :
    C₀ + J*u + 5*x*(a*r + b*s) + 5*b*(A₀ + f*u - x*s) =
    C₀ + 5*b*A₀ + 5*x*a*r + (J+5*b*f)*u := by ring

theorem incompatible_tail {K : Type*} [Field K] [CharZero K] (F G : K)
    (hf : F = -3) (hg : G = 16*F+8) (hs : 2*G = 8*F) : False := by
  rw [hg,hf] at hs
  norm_num at hs

def r1 (x : A) := 8*x^5 - 10*x^4 + 14*x^3 - 6*x^2 + 10*x - 3

theorem step1 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    x ^ 29 = r1 x := by
  unfold primitivePart at h
  have p6 : x ^ 6 = 11*x^5 + 7*x^4 - 7*x^3 - 4*x^2 + x - 2 := by
    linear_combination (6) * h + (-139*x^6 + 17*x^5 - 95*x^4 - 277*x^3 - 166*x^2 - 77*x - 86) * hp
  have p7 : x ^ 7 = 12*x^5 + 12*x^4 + 6*x^3 - 14*x^2 + 9*x + 7 := by
    rw [pow_succ x 6,p6]
    linear_combination (8) * h + (-185*x^6 + 23*x^5 - 127*x^4 - 370*x^3 - 221*x^2 - 103*x - 115) * hp
  have p14 : x ^ 14 = 12*x^5 - 11*x^4 + 5*x^2 + 14*x + 3 := by
    rw [show x^14 = x^7 * x^7 from pow_add x 7 7,p7]
    linear_combination (-6*x^4 + 9*x^3 - 13*x^2 - x - 7) * h + (144*x^10 - 216*x^9 + 432*x^8 + 114*x^7 + 112*x^6 + 431*x^5 + 504*x^4 + 383*x^3 + 389*x^2 + 108*x + 102) * hp
  have p28 : x ^ 28 = -13*x^5 + 6*x^4 - 6*x^3 + 10*x^2 - 6 := by
    rw [show x^28 = x^14 * x^14 from pow_add x 14 14,p14]
    linear_combination (-6*x^4 + 3*x^3 - 8*x^2 - x - 13) * h + (144*x^10 - 96*x^9 + 293*x^8 + 234*x^7 + 460*x^6 + 334*x^5 + 519*x^4 + 693*x^3 + 495*x^2 + 184*x + 187) * hp
  rw [pow_succ x 28,p28]
  unfold r1
  linear_combination (9) * h + (-209*x^6 + 26*x^5 - 142*x^4 - 416*x^3 - 249*x^2 - 116*x - 129) * hp

def r2 (x : A) := 8*x^5 + 14*x^4 + 7*x^3 + 8*x^2 + 2*x + 13

theorem step2 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    (r1 x) ^ 29 = r2 x := by
  unfold primitivePart at h
  have p2 : (r1 x) ^ 2 = -10*x^5 - 3*x^4 + 8*x^3 + 11*x^2 - 11*x - 4 := by
    rw [pow_two]
    unfold r1
    linear_combination (7*x^4 - 13*x^3 - 6*x^2 + 3*x + 10) * h + (-160*x^10 + 316*x^9 + 2*x^8 - 218*x^7 + 295*x^6 + 515*x^5 - 51*x^4 - 289*x^3 - 225*x^2 - 173*x - 143) * hp
  have p3 : (r1 x) ^ 3 = 12*x^5 - 3*x^4 - 3*x^3 + 10*x^2 - 2*x + 13 := by
    rw [pow_succ (r1 x) 2,p2]
    unfold r1
    linear_combination (13*x^4 - 10*x^3 - 5*x^2 - 2*x - 3) * h + (-304*x^10 + 272*x^9 - 120*x^8 - 410*x^7 + 239*x^6 + 370*x^5 + 217*x^4 + 405*x^3 + 176*x^2 + 67*x + 43) * hp
  have p6 : (r1 x) ^ 6 = 7*x^4 - 5*x^3 - 12*x^2 - 4*x - 13 := by
    rw [show (r1 x)^6 = (r1 x)^3 * (r1 x)^3 from pow_add (r1 x) 3 3,p3]
    linear_combination (-6*x^4 - 5*x^3 - 11*x^2 + 13*x - 5) * h + (144*x^10 + 96*x^9 + 333*x^8 + 32*x^7 + 721*x^6 + 513*x^5 - 66*x^4 + 80*x^3 + 139*x^2 - 124*x + 78) * hp
  have p7 : (r1 x) ^ 7 = 6*x^5 + 5*x^4 + 12*x^3 + 3*x^2 - 3*x + 13 := by
    rw [pow_succ (r1 x) 6,p6]
    unfold r1
    linear_combination (-12*x^3 - 9*x^2 + 13*x - 9) * h + (280*x^9 + 170*x^8 - 136*x^7 + 942*x^6 + 512*x^5 - 53*x^4 + 334*x^3 + 214*x^2 - 75*x + 130) * hp
  have p14 : (r1 x) ^ 14 = -7*x^5 + 5*x^4 - 4*x^3 - 10*x^2 + x + 3 := by
    rw [show (r1 x)^14 = (r1 x)^7 * (r1 x)^7 from pow_add (r1 x) 7 7,p7]
    linear_combination (13*x^4 + 10*x^3 - 3*x^2 + 12*x + 5) * h + (-300*x^10 - 192*x^9 - 101*x^8 - 1040*x^7 - 851*x^6 - 473*x^5 - 863*x^4 - 658*x^3 - 246*x^2 - 239*x - 66) * hp
  have p28 : (r1 x) ^ 28 = 8*x^5 + 2*x^4 - 5*x^3 - 12*x^2 + 4*x + 11 := by
    rw [show (r1 x)^28 = (r1 x)^14 * (r1 x)^14 from pow_add (r1 x) 14 14,p14]
    linear_combination (4*x^4 + x^3 + 3*x^2 + 3*x - 6) * h + (-91*x^10 - 14*x^9 - 127*x^8 - 258*x^7 - 60*x^6 - 281*x^5 - 193*x^4 + 140*x^3 + 83*x^2 + 34*x + 86) * hp
  rw [pow_succ (r1 x) 28,p28]
  unfold r1 r2
  linear_combination (7*x^4 + 12*x^3 - 13*x + 7) * h + (-160*x^10 - 260*x^9 - 74*x^8 - 214*x^7 - 943*x^6 - 200*x^5 + 234*x^4 - 135*x^3 - 27*x^2 + 100*x - 102) * hp

def r3 (x : A) := 5*x^5 - 6*x^4 - 10*x^3 - 11*x^2 + 9*x + 7

theorem step3 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    (r2 x) ^ 29 = r3 x := by
  unfold primitivePart at h
  have p2 : (r2 x) ^ 2 = 11*x^5 + x^4 + 4*x^3 - 8*x^2 + 9*x - 4 := by
    rw [pow_two]
    unfold r2
    linear_combination (7*x^4 + 12*x^2 - 3*x - 3) * h + (-160*x^10 + 28*x^9 - 378*x^8 - 208*x^7 - 312*x^6 - 593*x^5 - 231*x^4 + 75*x^3 - 43*x^2 + 83*x + 49) * hp
  have p3 : (r2 x) ^ 3 = -10*x^5 + 7*x^4 - 8*x^3 - 7*x^2 + 3*x - 3 := by
    rw [pow_succ (r2 x) 2,p2]
    unfold r2
    linear_combination (6*x^4 - 6*x^3 - 11*x^2 - 2*x - 2) * h + (-136*x^10 + 162*x^9 + 147*x^8 - 165*x^7 + 326*x^6 + 631*x^5 + 418*x^4 + 378*x^3 + 235*x^2 + 58*x + 27) * hp
  have p6 : (r2 x) ^ 6 = 6*x^5 - 13*x^4 + 9*x^3 + 7*x^2 - 7*x + 3 := by
    rw [show (r2 x)^6 = (r2 x)^3 * (r2 x)^3 from pow_add (r2 x) 3 3,p3]
    linear_combination (-9*x^4 - 11*x^3 - 3*x^2 + 5*x - 11) * h + (212*x^10 + 224*x^9 + 187*x^8 + 466*x^7 + 1071*x^6 + 455*x^5 + 295*x^4 + 566*x^3 + 285*x^2 + 69*x + 158) * hp
  have p7 : (r2 x) ^ 7 = 8*x^5 - 4*x^4 - 13*x^3 - 7*x^2 + 12*x + 11 := by
    rw [pow_succ (r2 x) 6,p6]
    unfold r2
    linear_combination (-2*x^4 + 3*x^3 - 12*x^2 + 12*x - 3) * h + (48*x^10 - 76*x^9 + 316*x^8 - 263*x^7 + 211*x^6 + 302*x^5 - 188*x^4 - 79*x^3 + 105*x^2 - 137*x + 44) * hp
  have p14 : (r2 x) ^ 14 = 7*x^5 - 3*x^4 - 5*x^3 - 3*x^2 + 4*x + 8 := by
    rw [show (r2 x)^14 = (r2 x)^7 * (r2 x)^7 from pow_add (r2 x) 7 7,p7]
    linear_combination (7*x^4 + 12*x^3 - 14*x^2 + 7*x - 9) * h + (-160*x^10 - 260*x^9 + 242*x^8 - 716*x^7 - 284*x^6 + 97*x^5 - 60*x^4 + 214*x^3 + 360*x^2 + 24*x + 133) * hp
  have p28 : (r2 x) ^ 28 = 7*x^5 + 8*x^4 - 12*x^2 + 3 := by
    rw [show (r2 x)^28 = (r2 x)^14 * (r2 x)^14 from pow_add (r2 x) 14 14,p14]
    linear_combination (4*x^4 - 5*x^3 + 13*x^2 + 8*x + 9) * h + (-91*x^10 + 126*x^9 - 381*x^8 - 254*x^7 - 267*x^6 - 610*x^5 - 868*x^4 - 736*x^3 - 539*x^2 - 228*x - 127) * hp
  rw [pow_succ (r2 x) 28,p28]
  unfold r2 r3
  linear_combination (-12*x^4 - x^3 + x^2 + 10*x + 9) * h + (280*x^10 - 6*x^9 + 169*x^8 + 342*x^7 + 180*x^6 + 5*x^5 - 445*x^4 - 691*x^3 - 396*x^2 - 259*x - 128) * hp

def r4 (x : A) := -2*x^5 + 11*x^4 - 7*x^3 + 13*x^2 - 6*x + 5

theorem step4 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    (r3 x) ^ 29 = r4 x := by
  unfold primitivePart at h
  have p2 : (r3 x) ^ 2 = -2*x^5 - 9*x^4 + 8*x^3 - 7*x^2 + 5*x - 14 := by
    rw [pow_two]
    unfold r3
    linear_combination (5*x^4 + 14*x^3 + 8*x^2 + 8*x - 14) * h + (-115*x^10 - 312*x^9 - 226*x^8 - 614*x^7 - 553*x^6 - 982*x^5 - 626*x^4 + 110*x^3 + 168*x^2 + 69*x + 203) * hp
  have p3 : (r3 x) ^ 3 = 5*x^5 + 5*x^4 + 6*x^3 - 3*x^2 + 12*x - 6 := by
    rw [pow_succ (r3 x) 2,p2]
    unfold r3
    linear_combination (-2*x^4 + 12*x^3 - 10*x^2 - 12*x + 14) * h + (46*x^10 - 285*x^9 + 302*x^8 + 153*x^7 - 698*x^6 + 378*x^5 + 489*x^4 - 356*x^3 - 85*x^2 - 11*x - 204) * hp
  have p6 : (r3 x) ^ 6 = -2*x^5 - 2*x^4 - 14*x^3 - 8*x^2 + 3*x - 9 := by
    rw [show (r3 x)^6 = (r3 x)^3 * (r3 x)^3 from pow_add (r3 x) 3 3,p3]
    linear_combination (5*x^4 + 7*x^3 + 13*x^2 - 11*x - 10) * h + (-115*x^10 - 146*x^9 - 357*x^8 - 48*x^7 - 463*x^6 - 713*x^5 + 148*x^4 + 495*x^3 + 238*x^2 + 281*x + 145) * hp
  have p7 : (r3 x) ^ 7 = 6*x^5 - 7*x^4 - 3*x^3 - 11*x^2 + 6*x + 11 := by
    rw [pow_succ (r3 x) 6,p6]
    unfold r3
    linear_combination (-2*x^4 - 10*x^3 - 4*x^2 + 10*x + 10) * h + (46*x^10 + 226*x^9 + 94*x^8 + 10*x^7 + 385*x^6 + 363*x^5 - 353*x^4 - 548*x^3 - 345*x^2 - 274*x - 146) * hp
  have p14 : (r3 x) ^ 14 = -x^5 + 10*x^4 - 10*x^3 - 14*x^2 + 6*x - 13 := by
    rw [show (r3 x)^14 = (r3 x)^7 * (r3 x)^7 from pow_add (r3 x) 7 7,p7]
    linear_combination (13*x^4 - 13*x^3 - 3*x^2 - x - 4) * h + (-300*x^10 + 336*x^9 - 173*x^8 - 384*x^7 + 386*x^6 + 340*x^5 + 170*x^4 + 431*x^3 + 160*x^2 + 70*x + 62) * hp
  have p28 : (r3 x) ^ 28 = 12*x^5 - 2*x^4 + 6*x^3 + 9*x^2 + 8*x + 12 := by
    rw [show (r3 x)^28 = (r3 x)^14 * (r3 x)^14 from pow_add (r3 x) 14 14,p14]
    linear_combination (6*x^4 + 4*x^3 - 6*x^2 - 10*x + 7) * h + (-139*x^10 - 76*x^9 + 60*x^8 - 132*x^7 - 454*x^6 + 282*x^5 + 374*x^4 - 24*x^3 + 34*x^2 + 48*x - 95) * hp
  rw [pow_succ (r3 x) 28,p28]
  unfold r3 r4
  linear_combination (12*x^4 - 12*x^3 + 6*x^2 + 5*x + 5) * h + (-276*x^10 + 310*x^9 - 366*x^8 - 467*x^7 + 28*x^6 - 166*x^5 - 502*x^4 - 277*x^3 - 289*x^2 - 130*x - 69) * hp

def r5 (x : A) := 10*x^5 - 9*x^4 - 4*x^3 - 4*x^2 + 13*x - 11

theorem step5 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    (r4 x) ^ 29 = r5 x := by
  unfold primitivePart at h
  have p2 : (r4 x) ^ 2 = -6*x^5 - 14*x^4 - 4*x^3 + 10*x^2 + 3*x + 7 := by
    rw [pow_two]
    unfold r4
    linear_combination (-5*x^4 - 11*x^2 + 12*x - 4) * h + (116*x^10 - 16*x^9 + 339*x^8 - 86*x^7 + 452*x^6 + 360*x^5 - 102*x^4 - 14*x^3 + 120*x^2 - 123*x + 58) * hp
  have p3 : (r4 x) ^ 3 = -10*x^4 + 7*x^3 + x^2 + 2*x - 11 := by
    rw [pow_succ (r4 x) 2,p2]
    unfold r4
    linear_combination (14*x^4 + 13*x^3 - 6*x^2 + 11*x - 7) * h + (-324*x^10 - 262*x^9 - 48*x^8 - 1126*x^7 - 700*x^6 - 458*x^5 - 594*x^4 - 94*x^3 + 143*x^2 - 69*x + 102) * hp
  have p6 : (r4 x) ^ 6 = -8*x^5 - 2*x^3 + 14*x^2 - 13*x - 11 := by
    rw [show (r4 x)^6 = (r4 x)^3 * (r4 x)^3 from pow_add (r4 x) 3 3,p3]
    linear_combination (-9*x^2 - 11*x - 10) * h + (212*x^8 + 224*x^7 + 343*x^6 + 560*x^5 + 924*x^4 + 877*x^3 + 546*x^2 + 285*x + 148) * hp
  have p7 : (r4 x) ^ 7 = -x^5 - 11*x^4 + 7*x^3 - 14*x^2 + 13*x + 10 := by
    rw [pow_succ (r4 x) 6,p6]
    unfold r4
    linear_combination (9*x^4 + 6*x^3 - 4*x^2 - 3*x + 8) * h + (-208*x^10 - 116*x^9 - 30*x^8 - 458*x^7 - 649*x^6 - 36*x^5 - 77*x^4 - 328*x^3 - 125*x^2 - 60*x - 117) * hp
  have p14 : (r4 x) ^ 14 = -9*x^5 - 12*x^4 + 5*x^3 + 4*x^2 + 6*x - 8 := by
    rw [show (r4 x)^14 = (r4 x)^7 * (r4 x)^7 from pow_add (r4 x) 7 7,p7]
    linear_combination (6*x^4 - 5*x^3 - 9*x^2 - 4*x + 5) * h + (-139*x^10 + 134*x^9 + 103*x^8 - 136*x^7 + 91*x^6 + 538*x^5 + 339*x^4 + 59*x^3 + 38*x^2 + 2*x - 68) * hp
  have p28 : (r4 x) ^ 28 = -14*x^5 + 9*x^4 + 6*x^3 - 10*x^2 + 10*x + 3 := by
    rw [show (r4 x)^28 = (r4 x)^14 * (r4 x)^14 from pow_add (r4 x) 14 14,p14]
    linear_combination (-7*x^4 + x^3 - 4*x^2 - 9*x + 9) * h + (165*x^10 - 36*x^9 + 208*x^8 + 498*x^7 - 30*x^6 + 417*x^5 + 481*x^4 - 131*x^3 - 77*x^2 + 10*x - 127) * hp
  rw [pow_succ (r4 x) 28,p28]
  unfold r4 r5
  linear_combination (-6*x^4 + 4*x^3 + 10*x^2 + 9*x - 9) * h + (140*x^10 - 116*x^9 - 119*x^8 + 29*x^7 + 59*x^6 - 660*x^5 - 521*x^4 - 12*x^3 - 12*x^2 - 13*x + 130) * hp

def r6 (x : A) := x

theorem step6 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    (r5 x) ^ 29 = r6 x := by
  unfold primitivePart at h
  have p2 : (r5 x) ^ 2 = 7*x^5 - 4*x^4 + 13*x^3 - 7*x^2 - 6*x + 5 := by
    rw [pow_two]
    unfold r5
    linear_combination (-9*x^4 + 10*x^3 - 5*x^2 + x) * h + (212*x^10 - 264*x^9 + 287*x^8 + 220*x^7 - 119*x^6 + 39*x^5 + 97*x^4 - 108*x^3 + 68*x^2 - 24*x + 4) * hp
  have p3 : (r5 x) ^ 3 = -7*x^5 + x^4 - 3*x^3 - x^2 + 14*x + 11 := by
    rw [pow_succ (r5 x) 2,p2]
    unfold r5
    linear_combination (14*x^4 - 2*x^2 - 9*x + 5) * h + (-322*x^10 + 37*x^9 - 170*x^8 - 451*x^7 - 496*x^6 + 68*x^5 + 199*x^4 + 36*x^3 + 5*x^2 + 69*x - 74) * hp
  have p6 : (r5 x) ^ 6 = -7*x^5 + x^4 - 10*x^3 + 3*x^2 - 9*x - 11 := by
    rw [show (r5 x)^6 = (r5 x)^3 * (r5 x)^3 from pow_add (r5 x) 3 3,p3]
    linear_combination (4*x^4 - 11*x^3 - 9*x^2 - 11*x - 10) * h + (-91*x^10 + 266*x^9 + 115*x^8 + 218*x^7 + 733*x^6 + 810*x^5 + 997*x^4 + 1037*x^3 + 553*x^2 + 297*x + 148) * hp
  have p7 : (r5 x) ^ 7 = -2*x^5 + 5*x^4 - 9*x^3 + 14*x^2 - 8*x + 7 := by
    rw [pow_succ (r5 x) 6,p6]
    unfold r5
    linear_combination (-14*x^4 - 6*x^3 - 12*x^2 + 5*x - 6) * h + (322*x^10 + 101*x^9 + 479*x^8 + 596*x^7 + 1002*x^6 + 807*x^5 + 473*x^4 + 387*x^3 + 270*x^2 + 4*x + 90) * hp
  have p14 : (r5 x) ^ 14 = -2*x^5 + 11*x^4 + 14*x^3 - 11*x^2 - 2*x + 10 := by
    rw [show (r5 x)^14 = (r5 x)^7 * (r5 x)^7 from pow_add (r5 x) 7 7,p7]
    linear_combination (-5*x^4 - x^3 + x^2 + 4*x + 1) * h + (116*x^10 + 8*x^9 + 55*x^8 + 152*x^7 + 166*x^6 - 27*x^5 - 130*x^4 - 168*x^3 - 84*x^2 - 74*x - 13) * hp
  have p28 : (r5 x) ^ 28 = 6*x^4 - x^3 - 14*x^2 + 7*x + 12 := by
    rw [show (r5 x)^28 = (r5 x)^14 * (r5 x)^14 from pow_add (r5 x) 14 14,p14]
    linear_combination (-5*x^4 + 7*x^2 - 9*x + 3) * h + (116*x^10 - 16*x^9 - 81*x^8 + 472*x^7 - 69*x^6 - 122*x^5 + 256*x^4 + 32*x^3 - 75*x^2 + 89*x - 40) * hp
  rw [pow_succ (r5 x) 28,p28]
  unfold r5 r6
  linear_combination (12*x^3 + 9*x^2 + 7*x + 10) * h + (-276*x^9 - 176*x^8 - 331*x^7 - 902*x^6 - 823*x^5 - 890*x^4 - 952*x^3 - 489*x^2 - 226*x - 148) * hp

def u2 (x : A) := -5*x^5 - 5*x^4 + 4*x^3 + 2*x^2 + 5*x - 10

theorem inverse2 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    u2 x * (r2 x - x) = 1 := by
  unfold primitivePart at h
  unfold u2 r2
  linear_combination (-8*x^4 + 6*x^3 + 7*x^2 + 12*x + 13) * h + (184*x^10 - 166*x^9 - 21*x^8 + 17*x^7 - 431*x^6 - 540*x^5 - 921*x^4 - 1108*x^3 - 616*x^2 - 337*x - 191) * hp

def u3 (x : A) := 10*x^5 + x^4 + 8*x^3 + 13*x^2 - 2*x + 11

theorem inverse3 (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    u3 x * (r3 x - x) = 1 := by
  unfold primitivePart at h
  unfold u3 r3
  linear_combination (10*x^4 + 12*x^3 + 9*x^2 - 12*x - 4) * h + (-230*x^10 - 251*x^9 - 334*x^8 - 351*x^7 - 919*x^6 - 701*x^5 + 67*x^4 + 232*x^3 + 134*x^2 + 226*x + 60) * hp

theorem frobenius_relations (x : A) (hp : (29 : A) = 0) (h : primitivePart x = 0) :
    x ^ (29^6 : ℕ) = x ∧ u2 x * (x ^ (29^2 : ℕ) - x) = 1 ∧
    u3 x * (x ^ (29^3 : ℕ) - x) = 1 := by
  have v1 : x ^ (29^1 : ℕ) = r1 x := by rw [pow_one]; exact step1 x hp h
  have v2 : x ^ (29^2 : ℕ) = r2 x := by
    rw [pow_succ (29 : ℕ) 1, pow_mul, v1]
    exact step2 x hp h
  have v3 : x ^ (29^3 : ℕ) = r3 x := by
    rw [pow_succ (29 : ℕ) 2, pow_mul, v2]
    exact step3 x hp h
  have v4 : x ^ (29^4 : ℕ) = r4 x := by
    rw [pow_succ (29 : ℕ) 3, pow_mul, v3]
    exact step4 x hp h
  have v5 : x ^ (29^5 : ℕ) = r5 x := by
    rw [pow_succ (29 : ℕ) 4, pow_mul, v4]
    exact step5 x hp h
  have v6 : x ^ (29^6 : ℕ) = r6 x := by
    rw [pow_succ (29 : ℕ) 5, pow_mul, v5]
    exact step6 x hp h
  rw [v2,v3,v6]
  exact ⟨rfl,inverse2 x hp h,inverse3 x hp h⟩

#print axioms corrected_sum
#print axioms incompatible_tail
#print axioms frobenius_relations
end MultiplicationBudget.Ch3Shift
