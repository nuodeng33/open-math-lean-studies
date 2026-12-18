/-
Round 5 (results_round5.md, Theorem 10): distinct-step progression pairs, averaged over the
relative shift and/or step. This file formalizes the clean algebraic / linear-algebra parts:

* bilin_pow_four_le : (uᵀBv)⁴ ≤ ‖u‖⁴‖v‖⁴ · Σ_{j,j'} (Σ_i B i j B i j')²,
  i.e. ‖B‖⁴ ≤ tr((BᵀB)²) for every real rectangular matrix (the fourth-moment majorant).
* card_ge_mul_le    : Markov counting, #{x ∈ s : t ≤ f x} · t ≤ Σ_{x∈s} f x for f ≥ 0.
* shift_square      : Σ_x Σ_y g(x)g(x+h)g(x+y)g(x+y+h) = (Σ_z g(z)g(z+h))² on a finite
  additive group (the factorization behind the exact joint fourth-moment identity).
* joint_fourth_identity : over a finite field F, for j₁ ≠ j₂,
  Σ_a Σ_d χ(a+i₁−d j₁)χ(a+i₂−d j₁)χ(a+i₁−d j₂)χ(a+i₂−d j₂) = (Σ_z χ(z)χ(z+(i₂−i₁)))²,
  for ANY function χ : F → ℤ. (For the Legendre symbol and i₁ ≠ i₂ the right side is (−1)² = 1;
  that classical evaluation is cited in the paper, not formalized here.)
No analytic input is assumed in this file; there are no hypotheses beyond the displayed ones.
-/
import Mathlib

open Finset

namespace PaleyFrame
namespace Round5

theorem bilin_pow_four_le {m n : ℕ} (B : Fin m → Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, u i * B i j * v j) ^ 4 ≤
      (∑ i, u i ^ 2) ^ 2 * (∑ j, v j ^ 2) ^ 2 * ∑ j, ∑ j', (∑ i, B i j * B i j') ^ 2 := by
  set w : Fin m → ℝ := fun i => ∑ j, B i j * v j with hw
  have h1 : (∑ i, ∑ j, u i * B i j * v j) = ∑ i, u i * w i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hw, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
  have h2 : (∑ i, u i * w i) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, w i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  set M : Fin n → Fin n → ℝ := fun j j' => ∑ i, B i j * B i j' with hM
  have h3 : ∑ i, w i ^ 2 = ∑ p : Fin n × Fin n, (v p.1 * v p.2) * M p.1 p.2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [hw, hM, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_); ring
  have h4 : (∑ p : Fin n × Fin n, (v p.1 * v p.2) * M p.1 p.2) ^ 2 ≤
      (∑ p : Fin n × Fin n, (v p.1 * v p.2) ^ 2) * ∑ p : Fin n × Fin n, M p.1 p.2 ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h5 : ∑ p : Fin n × Fin n, (v p.1 * v p.2) ^ 2 = (∑ j, v j ^ 2) ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product, sq (∑ j, v j ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j' _ => ?_)); ring
  have h6 : ∑ p : Fin n × Fin n, M p.1 p.2 ^ 2 = ∑ j, ∑ j', (∑ i, B i j * B i j') ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hX : 0 ≤ (∑ i, u i * w i) ^ 2 := sq_nonneg _
  have hU : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hW : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [h1]
  calc (∑ i, u i * w i) ^ 4 = ((∑ i, u i * w i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, u i ^ 2) * ∑ i, w i ^ 2) ^ 2 := pow_le_pow_left₀ hX h2 2
    _ = (∑ i, u i ^ 2) ^ 2 * (∑ i, w i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i, u i ^ 2) ^ 2 * ((∑ j, v j ^ 2) ^ 2 * ∑ j, ∑ j', (∑ i, B i j * B i j') ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [h3, ← h5, ← h6]; exact h4
    _ = _ := by ring

theorem card_ge_mul_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) (t : ℝ) :
    ((s.filter (fun x => t ≤ f x)).card : ℝ) * t ≤ ∑ x ∈ s, f x := by
  calc ((s.filter (fun x => t ≤ f x)).card : ℝ) * t = ∑ x ∈ s.filter (fun x => t ≤ f x), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ s.filter (fun x => t ≤ f x), f x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ s, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x hx _ => hf x hx)

theorem shift_square {G : Type*} [AddCommGroup G] [Fintype G] (g : G → ℤ) (h : G) :
    ∑ x, ∑ y, g x * g (x + h) * g (x + y) * g (x + y + h) = (∑ z, g z * g (z + h)) ^ 2 := by
  have key : ∀ x : G, ∑ y, g (x + y) * g (x + y + h) = ∑ z, g z * g (z + h) := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => rfl)
  calc ∑ x, ∑ y, g x * g (x + h) * g (x + y) * g (x + y + h)
      = ∑ x, g x * g (x + h) * ∑ y, g (x + y) * g (x + y + h) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => ?_); ring
    _ = ∑ x, g x * g (x + h) * ∑ z, g z * g (z + h) := by simp only [key]
    _ = (∑ z, g z * g (z + h)) ^ 2 := by rw [← Finset.sum_mul, sq]

theorem joint_fourth_identity {F : Type*} [Field F] [Fintype F] (χ : F → ℤ)
    (i₁ i₂ j₁ j₂ : F) (hj : j₁ ≠ j₂) :
    ∑ a, ∑ d, χ (a + i₁ - d * j₁) * χ (a + i₂ - d * j₁) * χ (a + i₁ - d * j₂) *
        χ (a + i₂ - d * j₂) = (∑ z, χ z * χ (z + (i₂ - i₁))) ^ 2 := by
  set h := i₂ - i₁
  set g : F := j₂ - j₁ with hg
  have hg0 : g ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
  set K : F → F → ℤ := fun x y => χ x * χ (x + h) * χ (x + y) * χ (x + y + h) with hK
  -- for each d, substitute x = a + i₁ - d j₁
  have step1 : ∀ d : F, ∑ a, χ (a + i₁ - d * j₁) * χ (a + i₂ - d * j₁) * χ (a + i₁ - d * j₂) *
      χ (a + i₂ - d * j₂) = ∑ x, K x (-(d * g)) := by
    intro d
    refine Fintype.sum_equiv (Equiv.addRight (i₁ - d * j₁)) _ _ (fun a => ?_)
    simp only [hK, Equiv.coe_addRight, h, hg]
    congr 1; congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring
  rw [Finset.sum_comm]
  simp only [step1]
  rw [Finset.sum_comm]
  have step2 : ∀ x : F, ∑ d, K x (-(d * g)) = ∑ y, K x y := by
    intro x
    have hb : Function.Bijective (fun d : F => -(d * g)) := by
      constructor
      · intro d₁ d₂ hd
        have : d₁ * g = d₂ * g := neg_inj.mp hd
        exact mul_right_cancel₀ hg0 this
      · intro y; refine ⟨-(y / g), ?_⟩; field_simp
    exact Fintype.sum_bijective _ hb _ _ (fun d => rfl)
  simp only [step2]
  exact shift_square χ h

end Round5
end PaleyFrame
