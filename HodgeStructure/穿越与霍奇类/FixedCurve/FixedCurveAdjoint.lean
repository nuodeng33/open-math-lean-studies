import FixedCurveMain

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q}

structure Pairing (T : Transfer F.flip B Q) where
  src : A →ₗ[ℚ] Module.Dual ℚ A
  dbl : S →ₗ[ℚ] Module.Dual ℚ S
  mid : V →ₗ[ℚ] Module.Dual ℚ V
  big : B →ₗ[ℚ] Module.Dual ℚ B
  tgt : Q →ₗ[ℚ] Module.Dual ℚ Q
  diag : ∀ x y, dbl (D.d x) y = src x (D.t y)
  first : ∀ x y, dbl (D.l x) y = src x (D.u y)
  second : ∀ x y, dbl (D.r x) y = src x (D.v y)
  line_a : ∀ y z, mid (G.a y) z = dbl y (G.t z)
  line_b : ∀ y z, mid (G.b y) z = dbl y (G.u z)
  blow : ∀ z b, big (T.lift z) b = mid z (T.back b)
  finite : ∀ b q, tgt (T.down b) q = big b (T.up q)

end FixedCurve
