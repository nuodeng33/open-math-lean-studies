import KSFinalEnergy

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]


namespace Energy
variable (G : Energy K X) (A P T : Module.End K X)
    (x : X) (hx : x ≠ 0) (e c : K) (hc : 0 < c) (ht : G.similar T c)
    (h0 : P x = 0) (h1 : P (T x) = T x) (ha : A (T x) = T (A x))

include hc ht h0 h1 ha

theorem cost_pair (he : G.within A P e) :
    2 * G.sq (A x - (2:K)⁻¹ • x) + G.sq x / 2 ≤ 2 * e^2 * G.sq x := by
  have h := he x
  rw [h0,sub_zero] at h
  have h' := he (T x)
  rw [h1,ha,← map_sub] at h'
  have hsim (v) : G.sq (T v) = c * G.sq v := ht v v
  rw [hsim,hsim,mul_left_comm] at h'
  have h'' := le_of_mul_le_mul_left h' hc
  rw [← G.midpoint]
  linarith

include hx

theorem lower (he : 0 ≤ e) (herr : G.within A P e) : (2:K)⁻¹ ≤ e := by
  have h := G.cost_pair A P T x e c hc ht h0 h1 ha herr
  by_contra! hlt
  have hsq : e^2 < 1/4 := by nlinarith
  have hn := mul_lt_mul_of_pos_right hsq (show 0 < G.sq x from G.pos _ hx)
  linarith [G.nonneg (A x - (2:K)⁻¹ • x)]

omit hx in
theorem at_half (he : G.within A P (2:K)⁻¹) :
    A x = (2:K)⁻¹ • x ∧ A (T x) = (2:K)⁻¹ • T x := by
  have h := G.cost_pair A P T x (2:K)⁻¹ c hc ht h0 h1 ha he
  have eq := sub_eq_zero.mp (G.vanishes _ (show G.sq (A x - (2:K)⁻¹ • x) ≤ 0 from by linarith))
  exact ⟨eq,by rw [ha,eq,map_smul]⟩

omit hx hc ht h0 h1 ha in
theorem upper (hp : G.orthogonal P) (he : (2:K)⁻¹ ≤ e) :
    G.within ((2:K)⁻¹ • 1) P e := by
  intro y
  rw [LinearMap.smul_apply,one_apply_eq_self,G.midpoint_error P hp]
  have h : (1:K)/4 ≤ e^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (G.nonneg y)]

omit ha in
/-- The pair gives one fixed-target lower bound against the whole
    background algebra. Orthogonality supplies the matching upper bound. -/
theorem threshold (R : Subalgebra K (Module.End K X)) (hp : G.orthogonal P)
    (hR : ∀ A ∈ R, A (T x) = T (A x)) (he : 0 ≤ e) :
    (∃ A ∈ R, G.within A P e) ↔ (2:K)⁻¹ ≤ e := by
  constructor
  · rintro ⟨S,hS,h⟩
    exact G.lower S P T x hx e c hc ht h0 h1 (hR _ hS) he h
  · intro h
    exact ⟨_,R.smul_mem R.one_mem _,G.upper P e hp h⟩

end Energy

end
end KSFinal
