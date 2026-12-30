module

public import LogRank.TileDualVolume

/-! A near-minimizer for normalized volume gives a uniform lower
bound for all integral dual lists, of arbitrary length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k m : ℕ}
open Module

variable [FiniteDimensional ℝ E]

theorem dual_price (b : Basis (Fin n) ℝ E) {l C : ℝ} (hl : 0 < l)
    (hmin : ∀ {t : ℕ} (v : Fin t → E), (∀ i, v i ∈ Submodule.span ℤ (Set.range b)) →
      LinearIndependent ℝ v → l^t ≤ mass v)
    (hmax : mass b ≤ C*l^n) (w : Fin k → E)
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i) (b j) = z) (hi : LinearIndependent ℝ w) :
    1 ≤ C * l^k * mass w := by
  have hk : k ≤ n := by
    have h := hi.fintype_card_le_finrank
    rwa [finrank_eq_card_basis b,Fintype.card_fin,Fintype.card_fin] at h
  obtain ⟨u,hu,hv,_,he⟩ := dual_complement b w hw hi
  apply le_of_mul_le_mul_left _ (pow_pos hl (n-k))
  calc
    _ = l^(n-k) := mul_one _
    _ ≤ mass u := hmin u hu hv
    _ ≤ mass w * mass b := he
    _ ≤ mass w * (C*l^n) := mul_le_mul_of_nonneg_left hmax (mass_nonneg w)
    _ = _ := by rw [← mul_assoc (l^(n-k)) (C*l^k),mul_left_comm (l^(n-k)) C,
      ← pow_add,Nat.sub_add_cancel hk,mul_comm (mass w)]

theorem dual (b : Basis (Fin n) ℝ E) {l : ℝ} (hl : 0 < l)
    (hmin : ∀ {t : ℕ} (v : Fin t → E), (∀ i, v i ∈ Submodule.span ℤ (Set.range b)) →
      LinearIndependent ℝ v → l^t ≤ mass v)
    (hmax : mass b ≤ 2*l^n) (w : Fin k → E)
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i) (b j) = z) (hi : LinearIndependent ℝ w) :
    1 ≤ mass (fun i => (2*l) • w i) := by
  by_cases h : k = 0
  · subst k
    simp [mass]
  rw [mass_scale,abs_of_pos (by positivity : 0 < 2*l),mul_pow]
  apply (dual_price b hl hmin hmax w hw hi).trans
  have hp : (2:ℝ) ≤ 2^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ k)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
    (mass_nonneg _)

end LogRank.Tile
