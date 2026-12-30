import KSFinalReadCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]


/-- Rational or real positive definite bilinear form. All error comparisons
    below are made by squaring, without adjoining square roots. -/
structure Energy (K X : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module K X] where
  B : X →ₗ[K] X →ₗ[K] K
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x

namespace Energy
variable (G : Energy K X)

def sq (x : X) := G.B x x

theorem nonneg (x : X) : 0 ≤ G.sq x := by
  by_cases hx : x = 0
  · simp [sq,hx]
  exact (G.pos x hx).le

theorem vanishes (x : X) (h : G.sq x ≤ 0) : x = 0 :=
  Classical.byContradiction fun hx => (G.pos x hx).not_ge h

theorem sq_smul (c : K) (x : X) : G.sq (c • x) = c^2 * G.sq x := by
  simp only [sq,map_smul,LinearMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]

theorem sq_add (x y : X) : G.sq (x+y) = G.sq x + 2*G.B x y + G.sq y := by
  simp only [sq,map_add,LinearMap.add_apply,G.symm y x]
  ring

theorem sq_sub (x y : X) : G.sq (x-y) = G.sq x - 2*G.B x y + G.sq y := by
  simp only [sq,map_sub,LinearMap.sub_apply,G.symm y x]
  ring

theorem midpoint (x y : X) :
    G.sq y + G.sq (y-x) = 2 * G.sq (y-(2:K)⁻¹ • x) + G.sq x / 2 := by
  rw [G.sq_sub,G.sq_sub,G.sq_smul,map_smul,smul_eq_mul]
  ring

def within (A P : Module.End K X) (e : K) : Prop :=
  ∀ x, G.sq (A x - P x) ≤ e^2 * G.sq x

def similar (T : Module.End K X) (c : K) : Prop :=
  ∀ x y, G.B (T x) (T y) = c * G.B x y

def orthogonal (P : Module.End K X) : Prop :=
  ∀ x, G.B (P x) (x - P x) = 0

theorem midpoint_error (P : Module.End K X) (hp : G.orthogonal P) (x : X) :
    G.sq ((2:K)⁻¹ • x - P x) = G.sq x / 4 := by
  have hh := hp x
  rw [map_sub,G.symm] at hh
  rw [G.sq_sub,G.sq_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  unfold sq
  rw [sub_eq_zero.mp hh]
  ring

end Energy

end
end KSFinal
