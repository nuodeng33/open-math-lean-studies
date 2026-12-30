module

public import LogRank.TileShortBase

/-! The squared volume of every independent integral list is a positive natural number. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n k t : ℕ} {X : Type} [Fintype X]

theorem integral_inner {u v : EuclideanSpace ℝ X} (hu : integral u) (hv : integral v) :
    ∃ z : ℤ, inner ℝ u v = z := by
  choose a ha using hu
  choose b hb using hv
  refine ⟨∑ i, a i * b i, ?_⟩
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply,ha,hb,Int.cast_sum,Int.cast_mul]

theorem integral_mass_sq {u : Fin t → EuclideanSpace ℝ X} (hu : ∀ i, integral (u i)) :
    ∃ d : ℕ, mass u ^ 2 = d := by
  choose z hz using fun i j => integral_inner (hu i) (hu j)
  let A : Matrix (Fin t) (Fin t) ℤ := Matrix.of z
  have he : gram ℝ u = (Int.castRingHom ℝ).mapMatrix A := by
    ext i j
    exact hz i j
  have h : mass u ^ 2 = (A.det : ℝ) := by
    rw [mass_sq,he,← RingHom.map_det]
    rfl
  have hp : 0 ≤ A.det := by exact_mod_cast ((sq_nonneg (mass u)).trans_eq h)
  exact ⟨A.det.toNat,h.trans (by exact_mod_cast (Int.toNat_of_nonneg hp).symm)⟩

theorem width_one (V : Submodule ℝ (EuclideanSpace ℝ X)) : width V 1 := by
  intro t u hi _ hu
  obtain ⟨d,hd⟩ := integral_mass_sq hu
  have hp : 0 < (d : ℝ) := (pow_pos (mass_pos hi) 2).trans_eq hd
  have hn : 1 ≤ d := by exact_mod_cast (Nat.cast_pos.mp hp)
  rw [one_pow]
  apply (sq_le_sq₀ (by norm_num) (mass_nonneg u)).mp
  rw [hd,one_pow]
  exact_mod_cast hn

end LogRank.Tile
