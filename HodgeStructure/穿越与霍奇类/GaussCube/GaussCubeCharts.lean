import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Coordinate changes on the Gaussian quotient. The open loci are essential:
    X = 0 is the omitted two-torsion section. -/
namespace GaussCube
variable {F : Type*} [Field F]

def den (P s : F) := P * s^2 * (s-1)

def residual (P Q s X Y : F) :=
  Y^2 - X^3 - P*Q*s^3*(s-1)^3*X

def model (P Q s c w : F) :=
  c*w^2 - s*(s-1)*(c^2*P*s + Q*(s-1))

theorem product_model (P Q s t x y : F)
    (e : y^2 = x^3+x) (h : t^4 = P*Q*s^3*(s-1)^3) :
    residual P Q s (x*t^2) (y*t^3) = 0 := by
  unfold residual
  rw [mul_pow, e, ← h]
  ring

theorem compare_eq (P Q s c w : F) :
    residual P Q s (c * den P s) (w * (c * den P s)) =
      c * den P s ^ 2 * model P Q s c w := by
  unfold residual model den
  ring

theorem chart_iff (P Q s c w : F) (hd : den P s ≠ 0) (hc : c ≠ 0) :
    residual P Q s (c * den P s) (w * (c * den P s)) = 0 ↔
      model P Q s c w = 0 := by
  rw [compare_eq, mul_eq_zero]
  exact or_iff_right (mul_ne_zero hc (pow_ne_zero _ hd))

theorem point_iff (P Q s X Y : F) (hd : den P s ≠ 0) (hx : X ≠ 0) :
    residual P Q s X Y = 0 ↔ model P Q s (X / den P s) (Y / X) = 0 := by
  have t := chart_iff P Q s (X / den P s) (Y / X) hd (div_ne_zero hx hd)
  rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hx] at t
  exact t

def QuarticOpen (P Q s : F) :=
  {z : F × F // z.1 ≠ 0 ∧ residual P Q s z.1 z.2 = 0}

def PencilOpen (P Q s : F) :=
  {z : F × F // z.1 ≠ 0 ∧ model P Q s z.1 z.2 = 0}

def forward (P Q s : F) (hd : den P s ≠ 0) (a : QuarticOpen P Q s) :
    PencilOpen P Q s :=
  ⟨(a.val.1 / den P s, a.val.2 / a.val.1),
    div_ne_zero a.property.1 hd, (point_iff _ _ _ _ _ hd a.property.1).mp a.property.2⟩

def backward (P Q s : F) (hd : den P s ≠ 0) (a : PencilOpen P Q s) :
    QuarticOpen P Q s :=
  ⟨(a.val.1 * den P s, a.val.2 * (a.val.1 * den P s)),
    mul_ne_zero a.property.1 hd, (chart_iff _ _ _ _ _ hd a.property.1).mpr a.property.2⟩

theorem inverse_left (P Q s : F) (hd : den P s ≠ 0) (a : QuarticOpen P Q s) :
    backward P Q s hd (forward P Q s hd a) = a := by
  apply Subtype.ext
  change (a.val.1 / den P s * den P s,
      a.val.2 / a.val.1 * (a.val.1 / den P s * den P s)) = a.val
  rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ a.property.1]

theorem inverse_right (P Q s : F) (hd : den P s ≠ 0) (a : PencilOpen P Q s) :
    forward P Q s hd (backward P Q s hd a) = a := by
  apply Subtype.ext
  change (a.val.1 * den P s / den P s,
      a.val.2 * (a.val.1 * den P s) / (a.val.1 * den P s)) = a.val
  rw [mul_div_cancel_right₀ _ hd, mul_div_cancel_right₀ _ (mul_ne_zero a.property.1 hd)]

theorem chart_bijection (P Q s : F) (hd : den P s ≠ 0) :
    Function.Bijective (forward P Q s hd) := by
  exact ⟨(show Function.LeftInverse (backward P Q s hd) (forward P Q s hd)
    from inverse_left P Q s hd).injective, fun b => ⟨_, inverse_right P Q s hd b⟩⟩

theorem transfer (P Q s t x y : F) (hd : den P s ≠ 0) (hx : x*t^2 ≠ 0)
    (e : y^2 = x^3+x) (h : t^4 = P*Q*s^3*(s-1)^3) :
    model P Q s (x*t^2 / den P s) (y*t^3 / (x*t^2)) = 0 :=
  (point_iff _ _ _ _ _ hd hx).mp (product_model P Q s t x y e h)

theorem fixed_parameter (P Q s c w v d : F) (hv : v^2 = c) (hd : d^3 = c^2) :
    model P Q s c w = 0 ↔
      (v*w)^2 = s*(s-1)*(d^3*P*s + Q*(s-1)) := by
  unfold model
  rw [mul_pow, hv, hd, sub_eq_zero]

theorem graph_change (s c n A B : F) :
    model ((s-1)*A) (s*B) s c (s*(s-1)*n) =
      s^2*(s-1)^2*(c*n^2 - c^2*A - B) := by
  unfold model
  ring

end GaussCube
