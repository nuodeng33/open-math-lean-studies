import KSFinalOblique
import Mathlib.Algebra.Order.Field.Basic

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]


namespace Energy
variable {G : Energy K X} {u v : X} {P L : Module.End K X} {d : K}
    (h : G.Oblique u v P L d)
include h


theorem Oblique.pair_bound (A : X → X) (ha : G.B v (A u) = 0 ∧ G.B u (A v) = 0)
    (e : K) (he : 0 ≤ e) (he' : ∀ x, G.sq (A x-P x) ≤ e^2*G.sq x) :
    factor d / 2 ≤ e := by
  have ht := h.bessel (A v - P v)
  have hu := h.bessel (A u - P u)
  have hx := he' v
  have hy := he' u
  rw [h.vv] at hx
  rw [h.uu] at hy
  rw [map_sub,ha.2,h.cross_v] at ht
  rw [map_sub (G.B v),ha.1,h.cross_u] at hu
  have hl : |d|^2 ≤ (2*e)^2 := by
    rw [sq_abs]
    linarith [sq_nonneg (G.B v (A v - P v))]
  have hr : (|d|⁻¹)^2 ≤ (2*e)^2 := by
    rw [← abs_inv,sq_abs]
    linarith [sq_nonneg (G.B u (A u - P u))]
  have hh : 0 ≤ 2*e := by positivity
  have h1 : |d| ≤ 2*e := le_of_sq_le_sq hl hh
  have h2 : |d|⁻¹ ≤ 2*e := le_of_sq_le_sq hr hh
  have h3 := max_le h1 h2
  unfold factor
  linarith

theorem Oblique.inevitable (A : Module.End K X) (ha : G.separates u v A)
    (e : K) (he : 0 ≤ e) (he' : G.within A P e) : factor d / 2 ≤ e :=
  h.pair_bound A ha e he he'

theorem Oblique.line_q (x : X) :
    G.sq ((2:K)⁻¹ • x - P x) =
      G.sq x/4 + (((d⁻¹)^2-1)*(G.B u x)^2 + (d^2-1)*(G.B v x)^2)/256 := by
  let z := (2:K)⁻¹ • x - (P+L) x
  have hu : G.B z u = -G.B u x/2 := by
    rw [G.symm]
    unfold z
    rw [map_sub,map_smul,h.first,smul_eq_mul]
    ring
  have hv : G.B z v = -G.B v x/2 := by
    rw [G.symm]
    unfold z
    rw [map_sub,map_smul,h.second,smul_eq_mul]
    ring
  have hh : (2:K)⁻¹ • x - P x = z + L x := by unfold z;rw [LinearMap.add_apply];abel
  have hz : G.sq z = G.sq x / 4 := G.midpoint_error _ h.total _
  rw [hh,G.sq_add,hz,h.line,G.sq_add,G.sq_smul,G.sq_smul,h.uu,h.vv,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hu,hv,
    map_smul,map_smul,LinearMap.smul_apply,h.uv,smul_zero,smul_zero]
  ring

theorem Oblique.half_upper (e : K) (he : factor d / 2 ≤ e) :
    G.within ((2:K)⁻¹ • 1) P e := by
  intro x
  rw [LinearMap.smul_apply,one_apply_eq_self,h.line_q]
  have hg := factor_ge d h.nz
  have hl : d^2 ≤ (factor d)^2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have hr : (d⁻¹)^2 ≤ (factor d)^2 := by
    rw [← sq_abs d⁻¹,abs_inv]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (le_max_right _ _) _
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg (G.B v x))
  have h2 := mul_le_mul_of_nonneg_right hr (sq_nonneg (G.B u x))
  have h3 := mul_le_mul_of_nonneg_left (h.bessel x)
    (show 0 ≤ factor d ^ 2 - 1 by nlinarith)
  have h4 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ factor d / 2 by linarith) he 2) (G.nonneg x)
  linarith

theorem Oblique.exact (R : Subalgebra K (Module.End K X))
    (hr : ∀ A ∈ R, G.separates u v A) (e : K) (he : 0 ≤ e) :
    (∃ A ∈ R, G.within A P e) ↔ factor d / 2 ≤ e := by
  constructor
  · rintro ⟨A,ha,hb⟩
    exact h.inevitable A (hr _ ha) e he hb
  · intro hh
    exact ⟨_, R.smul_mem R.one_mem _,h.half_upper e hh⟩

end Energy

end
end KSFinal
