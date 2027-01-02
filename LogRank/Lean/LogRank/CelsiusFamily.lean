module

public import LogRank.CelsiusMultiplier
public import LogRank.CelsiusWeighted

/-! Sums over all field pairs are squared Gram norms with a common sample space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

theorem marked_family (F : J → FieldOf I) (hf : ∀ j, Within k (F j)) (hk : k+k ≤ d)
    (g : I → ℝ) :
    (∑ j, ∑ l, ∑ i, ∑ r, g i * g r * sqMean d (part i (F j) * part r (F l))) =
      energy d (fun z : J × Index I (d+1) => marked g z.2) (fun z => sample z.2 (F z.1)) := by
  rw [energy_family d (marked g) (fun j p => sample p (F j))]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => marked_expand g (hf j) (hf l) hk

theorem heated_family (F : J → FieldOf I) (hf : ∀ j, Within k (F j)) (hk : k+k ≤ d)
    (a : I → ℝ) :
    (∑ j, ∑ l, sqMean d (tintField a (F j) * tintField a (F l))) =
      energy d (fun z : J × Index I (d+1) => heated a z.2)
        (fun z => tintField a (sample z.2 (F z.1))) := by
  rw [energy_family d (heated a) (fun j p => tintField a (sample p (F j)))]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    heated_expand a (hf j) (hf l) hk (Nat.le_succ _)

theorem weighted_grad (F : J → FieldOf I) (hf : ∀ j, Within k (F j)) (hk : k+k ≤ d)
    (hg : ∀ i, 0 ≤ g i) (ha : ∀ i, 1 ≤ a i) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ p : Index I (d+1), t * marked g p ≤ heated a p) :
    t^2 * (∑ j, ∑ l, ∑ i, ∑ r, g i * g r *
      sqMean d (part i (F j) * part r (F l))) ≤
        ∑ j, ∑ l, sqMean d (tintField a (F j) * tintField a (F l)) := by
  let X (z : J × Index I (d+1)) := sample z.2 (F z.1)
  let W (z : J × Index I (d+1)) := marked g z.2
  let V (z : J × Index I (d+1)) := heated a z.2
  have hx (z) : Within k (X z) := within_sample z.2 (hf z.1)
  have hw (z) : 0 ≤ W z := marked_nn hg z.2
  have hv (z) : 0 ≤ V z := heated_nn a z.2
  have hy (z) : t * W z ≤ V z := hp z.2
  have h₁ := energy_scale hw ht hy d X
  have h₂ := energy_gain hv hx (show k ≤ d by omega) ha
  rw [marked_family F hf hk g,heated_family F hf hk a]
  exact h₁.trans h₂

end LogRank.Celsius
