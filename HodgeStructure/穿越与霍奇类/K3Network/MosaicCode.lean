import MosaicBound

namespace KSMosaic
open Finset
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {I J : Type} [Fintype I] [Fintype J]

theorem balanced (flip : Equiv.Perm I) (c : I → K)
    (hs : ∀ i, c (flip i) = -c i) : ∑ i, c i = 0 := by
  have he : (∑ i, c i) = -(∑ i, c i) := by
    calc
      _ = ∑ i, c (flip i) := (Equiv.sum_comp flip c).symm
      _ = _ := by simp_rw [hs, sum_neg_distrib]
  have hz : (2:K) * (∑ i, c i) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by decide : (2:ℕ) ≠ 0))

theorem weighted (flip : Equiv.Perm I) (c h k : I → K)
    (C : K) (hs : ∀ i, c (flip i) = -c i)
    (hw : ∀ i, h i + k i = C) (v : V) :
    (∑ i, ((c i * h i) • v + (c i * k i) • v)) = 0 := by
  simp_rw [← add_smul, ← mul_add, hw, ← sum_smul, ← sum_mul,
           balanced flip c hs, zero_mul, zero_smul]


theorem reciprocal {m k u : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (eq : m = k*u) :
    (k:K)⁻¹ = (u:K) / (m:K) := by
  have nz : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have nk : (k:K) ≠ 0 := Nat.cast_ne_zero.mpr hk
  apply (eq_div_iff nz).mpr
  rw [eq, Nat.cast_mul, inv_mul_cancel_left₀ nk]

theorem paired_scales (flip : Equiv.Perm I) (c : I → K)
    (hs : ∀ i, c (flip i) = -c i)
    (u v a b : I → ℕ) (m N : ℕ) (hm : m ≠ 0)
    (hp : ∀ i, u i + v i = N) (ha : ∀ i, m = a i * u i)
    (hb : ∀ i, m = b i * v i) (z : V) :
    (∑ i, ((c i * (a i:K)⁻¹) • z + (c i * (b i:K)⁻¹) • z)) = 0 := by
  refine weighted flip c _ _ ((N:K)/m) hs ?_ z
  intro i
  have pa : a i ≠ 0 := by intro e; exact hm (by rw [ha i,e,zero_mul])
  have pb : b i ≠ 0 := by intro e; exact hm (by rw [hb i,e,zero_mul])
  rw [reciprocal hm pa (ha i), reciprocal hm pb (hb i),
      ← add_div, ← Nat.cast_add, hp]

end KSMosaic
