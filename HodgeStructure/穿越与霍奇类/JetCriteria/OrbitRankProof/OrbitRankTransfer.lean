import OrbitRankPower
open Polynomial

namespace OrbitRank

variable {R S G ι V W : Type*} [CommRing R] [CommRing S] [Fintype ι]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W]

theorem through (ε : R →+* S) (ρ : G → R →+* R)
    (θ : V →+ W) (kill : ∀ a, pos ε ρ a → ∀ v : V, θ (a • v) = 0)
    (a : R) (ha : a ∈ cut ε ρ) : ∀ v : V, θ (a • v) = 0 := by
  change a ∈ Submodule.span R {b | pos ε ρ b} at ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact kill x hx
  | zero => intro v; rw [zero_smul, map_zero]
  | add x y _ _ h₁ h₂ =>
    intro v
    rw [add_smul, map_add, h₁ v, h₂ v, zero_add]
  | smul c x _ ih =>
    intro v
    rw [smul_eq_mul, mul_comm, mul_smul, ih]

noncomputable def component (w : ℕ → R) (p : R[X]) (m : ℕ) : R :=
  ∑ k ∈ Finset.range (m+1), w k * ((p ^ k).coeff m)

theorem bound (A : ι → R[X]) (ε : R →+* S) (ρ : G → R →+* R)
    (σ : G → Equiv.Perm ι) (hε : ∀ i, (A i).map ε = 0)
    (hρ : ∀ g i, (A i).map (ρ g) = A (σ g i))
    (q m : ℕ) (hr : ∀ i, (A i).natDegree ≤ q)
    (θ : V →+ W) (kill : ∀ a, pos ε ρ a → ∀ v : V, θ (a • v) = 0)
    (w : ℕ → R) (lam : ι → V)
    (nonzero : θ (∑ i, component w (A i) m • lam i) ≠ 0) :
    m ≤ (Fintype.card ι - 1) * q := by
  by_contra! hm
  apply nonzero
  rw [_root_.map_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply through ε ρ θ kill
  unfold component
  refine Submodule.sum_mem _ ?_
  intro k _
  exact Ideal.mul_mem_left _ _
    (consequence A ε ρ σ hε hρ q m hr hm i k)

end OrbitRank
