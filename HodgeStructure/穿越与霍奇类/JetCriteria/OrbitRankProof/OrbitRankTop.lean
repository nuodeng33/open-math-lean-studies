import OrbitRankTransfer
open Polynomial

namespace OrbitRank
variable {R S G ι V W : Type*} [CommRing R] [CommRing S] [Fintype ι]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W]
variable (A : ι → R[X]) (ε : R →+* S) (ρ : G → R →+* R)
    (σ : G → Equiv.Perm ι) (hε : ∀ i, (A i).map ε = 0)
    (hρ : ∀ g i, (A i).map (ρ g) = A (σ g i))
    (q : ℕ) (hq : 1 ≤ q) (hr : ∀ i, (A i).natDegree ≤ q)
    (θ : V →+ W) (kill : ∀ a, pos ε ρ a → ∀ v : V, θ (a • v) = 0)
    (w : ℕ → R) (lam : ι → V)

include σ hε hρ hq hr kill in
theorem edge (l : ℕ) (hl : l = Fintype.card ι - 1) :
    θ (∑ i, component w (A i) (l*q) • lam i) =
      θ (∑ i, (w l * (A i).coeff q ^ l) • lam i) := by
  rw [_root_.map_sum, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold component
  rw [Finset.sum_smul, _root_.map_sum, Finset.sum_eq_single_of_mem l]
  · rw [coeff_pow_of_natDegree_le (hr i)]
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left l hq))
  · intro k _ hkl
    rcases lt_or_gt_of_ne hkl with hk|hk
    · rw [low (A i) q k (l*q) (hr i) (Nat.mul_lt_mul_of_pos_right hk hq),
        mul_zero, zero_smul, map_zero]
    · exact through ε ρ θ kill _
        (Ideal.mul_mem_left _ _ (above A ε ρ σ hε hρ i k (l*q) (by omega))) _

include σ hε hρ hq hr kill in
theorem spectrum (m : ℕ)
    (nonzero : θ (∑ i, component w (A i) m • lam i) ≠ 0) :
    m ≤ (Fintype.card ι - 1) * q ∧
    (∀ l : ℕ, l = Fintype.card ι - 1 → m = l*q →
      θ (∑ i, (w l * (A i).coeff q ^ l) • lam i) ≠ 0) := by
  refine ⟨bound A ε ρ σ hε hρ q m hr θ kill w lam nonzero, ?_⟩
  intro l hl hm
  rw [← edge A ε ρ σ hε hρ q hq hr θ kill w lam l hl, ← hm]
  exact nonzero

end OrbitRank
