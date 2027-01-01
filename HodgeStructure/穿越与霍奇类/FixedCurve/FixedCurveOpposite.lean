import FixedCurveCurve

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

structure Signs (D : Diagonal A S) (G : Lines S V) where
  minus : S →ₗ[ℚ] S
  flip : V →ₗ[ℚ] V
  neg_d : ∀ x, minus (D.d x) = (2 : ℚ) • (D.l x + D.r x) - D.d x
  neg_l : ∀ x, minus (D.l x) = D.l x
  neg_r : ∀ x, minus (D.r x) = D.r x
  swap_a : ∀ y, flip (G.a y) = G.b (minus y)
  swap_b : ∀ y, flip (G.b y) = G.a (minus y)

variable {D : Diagonal A S} {G : Lines S V} (F : Signs D G)

theorem neg_eta (x : A) : F.minus (eta D x) = -eta D x := by
  simp only [eta,LinearMap.sub_apply,map_sub,F.neg_d,F.neg_l,F.neg_r]
  module

theorem fixes_pair (x : A) : F.flip (line G (eta D x)) = line G (eta D x) := by
  simp only [line,LinearMap.sub_apply,map_sub,F.swap_a,F.swap_b,neg_eta,map_neg]
  module

end FixedCurve
