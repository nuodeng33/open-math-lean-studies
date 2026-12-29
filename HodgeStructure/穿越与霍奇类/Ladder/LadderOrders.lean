import LadderTrace

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

variable {A : Type*} [Ring A] [Algebra ℚ A] {D p : A}
variable {B : Type*} [Ring B] [Algebra ℚ B]
theorem traceNonzero (τ : A →ₗ[ℚ] B) (P : B)
    (h : D*p = p*D) (hz : D*D = 0)
    (h0 : ∀ n : ℕ, τ (p^(n+1)) = r • P^(n+1))
    (h1 : ∀ n : ℕ, τ (D*p^n) = m • P^(n+1))
    (htop : P^256 ≠ 0)
    (hr : 0 < r) (hm : m ≠ 0) (hk : k ≠ 0) (hc : 0 < c)
    (hu : 0 < μ) (hN : 0 < N) (he : e = -N+512*k*m) (hf : f = m-1064*c*k)
    (s : 2*m*r + e*(m+1064*c*k) + f*(e-4*k*m) = 0)
    (ht : 1064*r*k*μ = 2*m*r+e*m-f*N)
    (remove : e ≠ 0 → c < μ ∧ r < N) (n : ℕ) (hn : n < 256) :
    τ ((D + (-f/r) • p)^(n+1)) ≠ 0 := by
  obtain ⟨_,_,hmiss⟩ := allEven hr hm hk hc hu hN he hf s ht remove
  have hf0 : f ≠ 0 := by simpa using hmiss 0 (by decide)
  have a : (n+1:ℚ)*m-f ≠ 0 := by simpa using hmiss (n+1) hn
  have hp : P^(n+1) ≠ 0 := fun he => htop (pow_eq_zero_of_le hn he)
  rw [traceStep τ P h hz h0 h1 hr.ne']
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hf0) hr.ne')) a) hp

end SlopeOrders
