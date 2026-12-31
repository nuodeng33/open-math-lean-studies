import DivisorCoverExpand

namespace DivisorCover
variable {A V : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup V] [Module ℚ V]

/-- After scaling the vertical variable, the common degree factor
is the p-th power of d. The inputs are exactly the mixed pushforwards. -/
def inputTable (P : A →ₗ[ℚ] V) (w l : A) (z background : V)
    (p h : ℕ) (B q d N : ℚ) : Prop :=
  ∀ j ≤ p, P (w^j * l^(p-j)) = (q^j * row h j B) • (d^p • background) +
    if j=p then (N*d)^p • z else 0

theorem actual_power (P : A →ₗ[ℚ] V) (w l : A) (z background : V)
    (p h : ℕ) (x B q d N : ℚ) (hd : d ≠ 0) (hn : N ≠ 0)
    (he : normalize p h x B = 0)
    (hp : inputTable P w l z background p h B q d N) :
    P (((N*d)⁻¹ • (w+((-x)*q) • l))^p) = z := by
  have hi := mixed P w l ((N*d)^p • z) (d^p • background) p h x B q hp
  rw [smul_pow,map_smul,hi,he,mul_zero,zero_smul,zero_add,smul_smul,
    inv_pow,inv_mul_cancel₀ (pow_ne_zero p (mul_ne_zero hn hd)),one_smul]

theorem pure_choice (p h : ℕ) (hp : 0 < p) :
    ∃ x B : ℚ, 0 < x ∧ 0 < B ∧
      ∀ (P : A →ₗ[ℚ] V) (w l : A) (z background : V)
        (q d N : ℚ), d ≠ 0 → N ≠ 0 → inputTable P w l z background p h B q d N →
        P (((N*d)⁻¹ • (w+((-x)*q) • l))^p) = z := by
  obtain ⟨x,B,hx,hb,e⟩ := no_background p h hp
  exact ⟨x,B,hx,hb,fun P w l z u q d N hd hn ht =>
    actual_power P w l z u p h x B q d N hd hn e ht⟩

end DivisorCover
