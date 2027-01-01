import MirrorTable
import MirrorRigid

namespace Mirror
namespace Atlas

variable {K I : Type*} [Field K] {C : Atlas K I} {m : ℕ}

/-- Local comparison after changing parameters.  In addition to the
ordinary valuation laws we use the pulled-back top-form relation and
one scalar piece of local information at every common non-pole. -/
structure Compare (X Y : C.MapData (m+4)) where
  A : C.F.Table X.x (m+2)
  B : C.F.Table Y.x (m+2)
  g : K
  unit : g ≠ 0
  atFinite : ∀ i ∉ C.poles, C.ord i g = 0
  pair : A.Y * C.F.D X.x ^ (m+2) = g * (B.Y * C.F.D Y.x ^ (m+2))
  product : ∀ i u v, u ≠ 0 → v ≠ 0 → C.ord i (u*v) = C.ord i u + C.ord i v
  stationary : ∀ i u, u ≠ 0 → C.F.D u = 0 → C.ord i u = 0
  distinguish : ∀ i ∉ C.poles,
      (X.root i = 0 ↔ Y.root i = 0) ∨ X.ram i = Y.ram i

namespace Compare
variable [CharZero K] {X Y : C.MapData (m+4)} (R : C.Compare X Y)

include R

theorem paired (i : I) (hi : i ∉ C.poles) :
    (m+2)*X.ram i + Y.root i = (m+2)*Y.ram i + X.root i := by
  have ax : R.A.Y ≠ 0 := R.A.top
  have ay : R.B.Y ≠ 0 := R.B.top
  have sx := R.stationary i _ (mul_ne_zero ax X.good) R.A.yukawa
  have sy := R.stationary i _ (mul_ne_zero ay Y.good) R.B.yukawa
  rw [R.product i _ _ ax X.good, X.regular i hi] at sx
  rw [R.product i _ _ ay Y.good, Y.regular i hi] at sy
  have e := congrArg (C.ord i) R.pair
  rw [R.product i _ _ ax (pow_ne_zero _ X.dx),
      R.product i _ _ R.unit (mul_ne_zero ay (pow_ne_zero _ Y.dx)),
      R.product i _ _ ay (pow_ne_zero _ Y.dx), C.opow _ _ _ X.dx, C.opow _ _ _ Y.dx,
      R.atFinite i hi, X.localD i hi,Y.localD i hi] at e
  apply Int.natCast_inj.mp
  rw [Nat.cast_add, Nat.cast_add _ (X.root i), Nat.cast_mul, Nat.cast_mul]
  linear_combination e - sx + sy

theorem same :
    X.x = X.slope Y * Y.x ∧
    (X.slope Y)^(m+4) = 1 ∧ X.x^(m+4) = Y.x^(m+4) :=
  MapData.Match.rigidity ⟨R.paired,R.distinguish⟩

end Compare
end Atlas
end Mirror
