module

public import LogRank.BlockProductSides

/-! Product mass and uniform area of a monochromatic rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset Grid
variable {X Y A B : Type} [Fintype A] [Fintype B]
  {f : X → Y → Bool} {k : ℕ} {c : Bool}

theorem weighted_area (hc : Covers f c k) (a : A → X) (b : B → Y)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hQ : ∑ y, q y = 1) :
    ∃ (U : Finset A) (V : Finset B) (d : Bool),
      1/((k:ℝ)+1)^2 ≤ (∑ x ∈ U, p x)*(∑ y ∈ V, q y) ∧
      ∀ x ∈ U, ∀ y ∈ V, f (a x) (b y) = d := by
  obtain ⟨U,V,d,hu,hv,hd⟩ := product_sides hc a b p q hp hP hq hQ
  refine ⟨U,V,d,?_,hd⟩
  have h := mul_le_mul hu hv (by positivity) (sum_nonneg fun x _ => hp x)
  rw [div_mul_div_comm, one_mul, ← sq] at h
  exact h

theorem weighted_rectangle (hc : Covers f c k) (hk : 0 < k) (a : A → X) (b : B → Y)
    (p : A → ℝ) (q : B → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : ∑ x, p x = 1)
    (hq : ∀ y, 0 ≤ q y) (hQ : ∑ y, q y = 1) :
    ∃ (U : Finset A) (V : Finset B) (d : Bool),
      1/(4*(k:ℝ)^2) ≤ (∑ x ∈ U, p x)*(∑ y ∈ V, q y) ∧
      ∀ x ∈ U, ∀ y ∈ V, f (a x) (b y) = d := by
  obtain ⟨U,V,d,h,hd⟩ := weighted_area hc a b p q hp hP hq hQ
  refine ⟨U,V,d,?_,hd⟩
  have he : ((k:ℝ)+1)^2 ≤ 4*k^2 := by
    rw [show 4*(k:ℝ)^2 = (2*k)^2 by ring]
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hk']) _
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity) he).trans h

private theorem uniform_total (A : Type) [Fintype A] [Nonempty A] :
    ∑ _ : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

theorem uniform_rectangle [Nonempty A] [Nonempty B] (hc : Covers f c k)
    (a : A → X) (b : B → Y) :
    ∃ (U : Finset A) (V : Finset B) (d : Bool),
      1 ≤ ((k:ℝ)+1)^2*(frac U * frac V) ∧
      ∀ x ∈ U, ∀ y ∈ V, f (a x) (b y) = d := by
  obtain ⟨U,V,d,hu,hd⟩ := weighted_area hc a b
    (fun _ => (Fintype.card A : ℝ)⁻¹) (fun _ => (Fintype.card B : ℝ)⁻¹)
    (fun _ => by positivity) (uniform_total A) (fun _ => by positivity) (uniform_total B)
  refine ⟨U,V,d,?_,hd⟩
  rw [div_le_iff₀ (by positivity), mul_comm _ (((k:ℝ)+1)^2)] at hu
  simpa only [frac, sum_const, nsmul_eq_mul, div_eq_mul_inv] using hu

end LogRank.BlockLift
