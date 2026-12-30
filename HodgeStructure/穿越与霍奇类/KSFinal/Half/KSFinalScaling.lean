import KSFinalFourCosts

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]


namespace Energy

/-- Two opposite scaling relations on just two rays. The estimator can be
    discontinuous and need not be homogeneous or linear. -/
def pairedScaling (G : Energy K X) (u v : X) (A : X → X) : Prop :=
  ∀ t : K, 0 < t →
    G.B v (A (t • u)) = t⁻¹ * G.B v (A u) ∧
    G.B u (A (t • v)) = t⁻¹ * G.B u (A v)

theorem scale_zero (a b e : K) (he : 0 ≤ e)
    (h : ∀ t : K, 0 < t → (t⁻¹ * a - t*b)^2 ≤ (t*e)^2) : a = 0 := by
  by_contra ha
  let M := |a| + |b| + e + 1
  have ha' := abs_pos.mpr ha
  have hm : 0 < M := by unfold M;positivity
  let t := |a|/M
  have ht : 0 < t := div_pos ha' hm
  have hlt : t < 1 := by
    rw [show t = |a|/M by rfl,div_lt_one hm]
    unfold M
    linarith [abs_nonneg b]
  have hz : |t⁻¹*a - t*b| ≤ t*e :=
    le_of_sq_le_sq (by rw [sq_abs];exact h t ht) (mul_nonneg ht.le he)
  have ht' : |t⁻¹ * a| ≤ t * (e+|b|) := by
    calc
      _ = |(t⁻¹*a-t*b)+t*b| := by rw [sub_add_cancel]
      _ ≤ |t⁻¹*a-t*b|+|t*b| := abs_add_le _ _
      _ ≤ t * (e+|b|) := by rw [mul_add,abs_mul,abs_of_pos ht];gcongr
  rw [abs_mul,abs_inv,abs_of_pos ht,inv_mul_le_iff₀ ht] at ht'
  have htm : t*M=|a| := div_mul_cancel₀ _ hm.ne'
  have ht2 : t * (e+|b|) < M := by
    apply lt_of_le_of_lt (mul_le_of_le_one_left (by positivity : 0 ≤ e+|b|) hlt.le)
    unfold M
    linarith
  exact (not_lt_of_ge ht') ((mul_lt_mul_of_pos_left ht2 ht).trans_eq htm)

variable {G : Energy K X} {u v : X} {P L : Module.End K X} {d : K}
    (h : G.Oblique u v P L d)
include h

theorem Oblique.scaling_lower (A : X → X) (ha : G.pairedScaling u v A)
    (e : K) (he : 0 ≤ e) (he' : ∀ x, G.sq (A x-P x) ≤ e^2*G.sq x) :
    factor d / 2 ≤ e := by
  apply h.pair_bound A _ e he he'
  constructor
  · apply scale_zero _ (G.B v (P u)) (64*e) (by positivity)
    intro t ht
    have h1 := h.bessel (A (t • u)-P (t • u))
    have h2 := he' (t • u)
    rw [G.sq_smul,h.uu] at h2
    have h3 : (G.B v (A (t • u)-P (t • u)))^2 ≤ (t*(64*e))^2 := by
      linarith [sq_nonneg (G.B u (A (t • u)-P (t • u)))]
    rw [map_sub,(ha t ht).1,map_smul,map_smul,smul_eq_mul] at h3
    exact h3
  · apply scale_zero _ (G.B u (P v)) (64*e) (by positivity)
    intro t ht
    have h1 := h.bessel (A (t • v)-P (t • v))
    have h2 := he' (t • v)
    rw [G.sq_smul,h.vv] at h2
    have h3 : (G.B u (A (t • v)-P (t • v)))^2 ≤ (t*(64*e))^2 := by
      linarith [sq_nonneg (G.B v (A (t • v)-P (t • v)))]
    rw [map_sub,(ha t ht).2,map_smul,map_smul,smul_eq_mul] at h3
    exact h3

end Energy

end
end KSFinal
