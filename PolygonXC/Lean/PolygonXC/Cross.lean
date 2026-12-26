module

public import PolygonXC.Axis

/-! Crossed products of slacks on one side of both supporting lines. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Axis
variable {I : Type} [LinearOrder I] (p : Axis I)

theorem crossedUp {a b c d : I} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    p.d d a * p.d c b ≤ p.d c a * p.d d b := by
  have hx := sub_nonneg.mpr (p.mx.monotone hbc)
  have hs := sub_nonneg.mpr (p.ms.monotone hbc)
  have ha := sub_nonneg.mpr (p.ms.monotone hab)
  have hd := sub_nonneg.mpr (p.mx.monotone hcd)
  have hu : (p.x c - p.x b) * (p.s b - p.s a) ≤ p.d c a - p.d c b := by
    linarith only [p.split c a b, p.nn b a]
  have hv : (p.x d - p.x c) * (p.s c - p.s b) ≤ p.d d b - p.d c b := by
    linarith only [p.split d b c, p.nn d c]
  have hp := mul_le_mul hu hv (mul_nonneg hd hs) ((mul_nonneg hx ha).trans hu)
  have hq := mul_le_mul_of_nonneg_right
    (p.bound hbc (le_refl c) (le_refl b) hbc) (mul_nonneg hd ha)
  have hE : p.d d a - p.d d b - p.d c a + p.d c b =
      (p.x d - p.x c) * (p.s b - p.s a) := by unfold Axis.d; ring
  linarith only [hp, hq, congrArg (fun z => z * p.d c b) hE]

theorem crossedDown {a b c d : I} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    p.d b c * p.d a d ≤ p.d a c * p.d b d := by
  have h := p.mirror.crossedUp (a := OrderDual.toDual d) (d := OrderDual.toDual a)
    (b := OrderDual.toDual c) (c := OrderDual.toDual b) hcd hbc hab
  simp only [mirror_d] at h
  change p.d a d * p.d b c ≤ p.d b d * p.d a c at h
  simpa only [mul_comm] using h

theorem go_left {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) : p.d b c ≤ p.d a c := by
  have h := mul_nonneg (sub_nonneg.mpr (p.mx.monotone hab))
    (sub_nonneg.mpr (p.ms.monotone hbc))
  linarith only [h, p.split a c b, p.nn a b]

theorem go_right {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) : p.d b a ≤ p.d c a := by
  have h := mul_nonneg (sub_nonneg.mpr (p.mx.monotone hbc))
    (sub_nonneg.mpr (p.ms.monotone hab))
  linarith only [h, p.split c a b, p.nn c b]

end PolygonXC.Axis
