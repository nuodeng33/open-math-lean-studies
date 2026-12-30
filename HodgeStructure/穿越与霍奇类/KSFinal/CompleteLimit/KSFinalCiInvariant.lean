import KSFinalCiBank

namespace KSFinal
namespace CompleteLimit

open Finset

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

namespace Pair

variable (R : Pair G V) (B : V →+ V →+ ℤ)
variable (hinv : ∀ (g : G) (x y : V), B (g • x) (g • y) = B x y)

include hinv

theorem sphere_form (v : V) :
    B R.sphere v = - B (R.torus + R.sphere) R.sphere * R.q v R.sphere := by
  have h := hinv R.wind R.torus v
  rw [R.wind_torus, R.step v, map_add (B _), map_zsmul, zsmul_eq_mul] at h
  rw [neg_mul, mul_comm]
  rw [map_add B, AddMonoidHom.add_apply] at h
  exact eq_neg_iff_add_eq_zero.mpr (add_left_cancel (a := B R.torus v)
    (by simpa [← add_assoc, map_add B] using h))

theorem orbit_form (g : G) (v : V) :
    B (g • R.sphere) v = - B (R.torus + R.sphere) R.sphere * R.q v (g • R.sphere) := by
  have hb := hinv g R.sphere (g⁻¹ • v)
  have hq := R.equiv g (g⁻¹ • v) R.sphere
  rw [smul_inv_smul] at hb hq
  rw [hb,hq]
  exact R.sphere_form B hinv _

theorem restriction {x : V} (hx : x ∈ R.van) (v : V) :
    B x v = - B (R.torus + R.sphere) R.sphere * R.q v x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact R.orbit_form B hinv g v
  | zero => simp
  | add x y _ _ ih jk => rw [map_add, AddMonoidHom.add_apply, map_add (R.q v), ih, jk, mul_add]
  | neg x _ ih => rw [map_neg, AddMonoidHom.neg_apply, map_neg, ih, mul_neg]

theorem isotropic : B R.torus R.torus = 0 := by
  rw [R.restriction B hinv R.spans R.torus, R.flat, mul_zero]

end Pair

end CompleteLimit
end KSFinal
