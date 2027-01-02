module

public import LogRank.JadeWeight
public import LogRank.SquareSlotWeighted

/-! Assign a tensor coordinate to its last visible band once, regardless of its number of slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def dial (u : Coef Z d) (N : ℕ) (R : ℝ) : Op Z d :=
  diagonal fun i => veil R (band u N i)

theorem latest (hr : 0 < R) (u : Coef Z d) (N : ℕ) (hs : 1 ≤ s)
    (y : Tape (Key Z d) s) :
    ∃ j ≤ N+1, (∏ l, veil R (band u N (y l)))^2 ≤
      veil R j ^ 2 * 4^s *
        (∏ l, W (bandTime (N+1)) (band u N (y l)) (bandTime j))^2 := by
  have hn : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => band u N (y i)) univ_nonempty
  let j := band u N (y i)
  refine ⟨j,band_bound u N _,?_⟩
  have h₀ : (∏ l, veil R (band u N (y l))) ≤ veil R j :=
    tape_weight (u := fun a => veil R (band u N a))
      (fun _ => (veil_pos hr _).le) (fun _ => veil_le hr _) y i
  have h₁ : (1/2:ℝ)^s ≤ ∏ l, W (bandTime (N+1)) (band u N (y l)) (bandTime j) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := (univ : Finset (Fin s))) (fun _ _ => by norm_num : ∀ _ ∈ _, (0:ℝ) ≤ 1/2)
        (fun l hl => W_at_band (bandTime (N+1)) (hi l hl))
  refine (pow_le_pow_left₀ (prod_nonneg fun _ _ => (veil_pos hr _).le) h₀ 2).trans ?_
  rw [mul_assoc]
  apply le_mul_of_one_le_right (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
    (by positivity : (0:ℝ) ≤ 4^s))
  rw [← pow_mul, Nat.mul_comm s 2, pow_mul, ← mul_pow]
  norm_num

end LogRank.Jade
