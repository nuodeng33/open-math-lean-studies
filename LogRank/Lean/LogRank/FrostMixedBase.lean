module

public import LogRank.MatchScaleContradiction

/-! A subset records the slots where the second summand is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {H L Z : Type} {g : ℕ}

def mixed (x y : H → ℝ) (w : L → ℝ) (T : Finset (Fin g)) : Match.Tensor H L g :=
  fun z => ∏ i, Match.pair (if i ∈ T then y else x) w (z.1 i,z.2 i)

theorem mix_sum (x y : H → ℝ) (w : L → ℝ) (g : ℕ) :
    Match.pure (x+y) w g = ∑ T : Finset (Fin g), mixed x y w T := by
  funext z
  rw [Match.pure,Finset.sum_apply]
  have hs (i : Fin g) : (x+y) (z.1 i) * w (z.2 i) =
      Match.pair y w (z.1 i,z.2 i) + Match.pair x w (z.1 i,z.2 i) := by
    rw [Pi.add_apply,add_mul,add_comm]
    rfl
  simp_rw [hs]
  rw [prod_add,powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  have ht (i : Fin g) : Match.pair (if i ∈ T then y else x) w (z.1 i,z.2 i) =
      if i ∈ T then Match.pair y w (z.1 i,z.2 i) else Match.pair x w (z.1 i,z.2 i) := by
    split <;> rfl
  simp only [mixed,ht,prod_ite,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff]

variable [Fintype H] [Fintype L] {x y : H → ℝ} {w : L → ℝ} {ρ : ℝ}

theorem mix_mass (hx : en x ≤ 1) (hy : en y ≤ ρ) (hw : en w = 1)
    (T : Finset (Fin g)) : en (mixed x y w T) ≤ ρ^T.card := by
  let f (i : Fin g) := Match.pair (if i ∈ T then y else x) w
  have he : en (mixed x y w T) = ∏ i, Match.mass (f i) := by
    simp only [en,dotProduct,mixed,← prod_mul_distrib]
    exact Match.sum_products (fun i z => f i z * f i z)
  rw [he]
  apply le_trans (b := ∏ i, if i ∈ T then ρ else 1)
  · refine prod_le_prod₀ (fun i _ => Match.mass_nonneg _) fun i _ => ?_
    unfold f
    rw [Match.mass_pair,show w ⬝ᵥ w = 1 from hw,mul_one]
    split
    · exact hy
    exact hx
  rw [prod_ite_mem,univ_inter,prod_const]

end LogRank.Frost
