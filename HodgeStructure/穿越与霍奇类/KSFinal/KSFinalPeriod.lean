import KSFinalScale

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


def similarity (f : M →ₗ[K] N) (c : K) (hc : c ≠ 0)
    (h : ∀ v, Q' (f v) = c * Q v) : even Q →ₐ[K] even Q' :=
  let d := Q'.comp f
  let g : ∀ v, Q v = c⁻¹ * d v := fun v => by
    change Q v = c⁻¹ * Q' (f v)
    rw [h, inv_mul_cancel_left₀ hc]
  (subEven (show d →qᵢ Q' from ⟨f,fun _ => rfl⟩)).comp
    (scaleEquiv Q d c⁻¹ (inv_ne_zero hc) g).toAlgHom

theorem similarity_pair (f : M →ₗ[K] N) (c : K) (hc : c ≠ 0)
    (h : ∀ v, Q' (f v) = c * Q v) (x y : M) :
    similarity f c hc h ((even.ι Q).bilin x y) =
      c⁻¹ • (even.ι Q').bilin (f x) (f y) := by
  let d := Q'.comp f
  let g : ∀ v, Q v = c⁻¹ * d v := fun v => by
    change Q v = c⁻¹ * Q' (f v)
    rw [h, inv_mul_cancel_left₀ hc]
  let i : d →qᵢ Q' := ⟨f,fun _ => rfl⟩
  change subEven i (scaleEven Q d c⁻¹ g ((even.ι Q).bilin x y)) = _
  rw [scaleEven_pair, map_smul, subEven_pair]
  rfl

theorem similarity_injective [Invertible (2 : K)]
    (f : M →ₗ[K] N) (c : K) (hc : c ≠ 0)
    (h : ∀ v, Q' (f v) = c * Q v) (hf : Function.Injective f) :
    Function.Injective (similarity f c hc h) := by
  let d := Q'.comp f
  let g : ∀ v, Q v = c⁻¹ * d v := fun v => by
    change Q v = c⁻¹ * Q' (f v)
    rw [h, inv_mul_cancel_left₀ hc]
  let i : d →qᵢ Q' := ⟨f,fun _ => rfl⟩
  exact (subEven_injective i hf).comp (scaleEquiv Q d c⁻¹ (inv_ne_zero hc) g).injective

/-- Oriented orthogonal pairs of common nonzero square give the period operator. -/
def period (Q : QuadraticForm K M) (x y : M) (r : K) : even Q :=
  r⁻¹ • (even.ι Q).bilin x y

theorem period_sq (x y : M) (r : K) (hr : r ≠ 0)
    (hx : Q x = r) (hy : Q y = r) (hxy : Q.IsOrtho x y) :
    period Q x y r * period Q x y r = -1 := by
  apply Subtype.ext
  change (r⁻¹ • (ι Q x * ι Q y)) * (r⁻¹ • (ι Q x * ι Q y)) = -(1 : CliffordAlgebra Q)
  have hswap : ι Q y * ι Q x = -(ι Q x * ι Q y) :=
    eq_neg_of_add_eq_zero_left (ι_mul_ι_add_swap_of_isOrtho hxy.symm)
  rw [smul_mul_assoc,mul_smul_comm, mul_assoc (ι Q x), ← mul_assoc (ι Q y), hswap,
      neg_mul, mul_neg, mul_assoc (ι Q x) (ι Q y), ι_sq_scalar, ← mul_assoc, ι_sq_scalar, hx, hy]
  rw [smul_neg, smul_neg, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul]
  rw [inv_mul_cancel_left₀ hr, ← map_mul, inv_mul_cancel₀ hr, map_one]

theorem period_transport (f : M →ₗ[K] N) (c : K) (hc : c ≠ 0)
    (h : ∀ v, Q' (f v) = c * Q v) (x y : M) (r : K) :
    similarity f c hc h (period Q x y r) = period Q' (f x) (f y) (c * r) := by
  rw [period, period, map_smul, similarity_pair, smul_smul, mul_inv_rev]

theorem intertwine_period (f : M →ₗ[K] N) (c : K) (hc : c ≠ 0)
    (h : ∀ v, Q' (f v) = c * Q v) (x y : M) (r : K) (z : even Q) :
    similarity f c hc h (period Q x y r * z) =
      period Q' (f x) (f y) (c * r) * similarity f c hc h z := by
  rw [map_mul, period_transport]

end
end KSFinal
