module

public import RankCompetition.NR01.TransferSeven

/-! A bound for independent choices among up to five ternary blocks and
any number of binary blocks, with arbitrary coordinate amplitudes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)}

theorem Masks.odd_tile_bound {J : Type*} [DecidableEq J]
    (hm : Masks u v A) (hn : 3 ≤ n) (ho : _root_.Odd n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (key : Fin n → J) (ht : ∀ c ∈ univ.image key, Tile A (univ.filter (fun x => key x = c))) :
    n ≤ 7 * (univ.image key).card := by
  have hb := sum_le_sum (s := univ.image key) (fun c hc => hm.seven hn ho he (ht c hc))
  rw [← card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem key hx),
      card_univ,Fintype.card_fin,sum_const,smul_eq_mul,mul_comm] at hb
  exact hb

lemma seven_arithmetic (k : ℕ) {m : ℕ} (hm : m ≤ 3) :
    8 * (7 * (3^m*2^k))^2 ≤ (8+(6+3*m+2*k)%2)*2^(6+3*m+2*k) := by
  rw [show (6+3*m+2*k)%2 = (6+3*m)%2 by omega,
    pow_add (2:ℕ) (6+3*m) (2*k),mul_comm 2 k,pow_mul]
  interval_cases m <;> norm_num [mul_pow] <;> nlinarith only [Nat.zero_le ((2^k)^2)]

theorem Masks.lower_five {J : Type*} [DecidableEq J]
    (hm : Masks u v A) (hn : 3 ≤ n) (ho : _root_.Odd n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (key : Fin n → J) (ht : ∀ c ∈ univ.image key, Tile A (univ.filter (fun x => key x = c)))
    {m k : ℕ} (hm' : m ≤ 3) (hr : 6+3*m+2*k ≤ r)
    (hk : (univ.image key).card ≤ 3^m*2^k) : prediction n ≤ r := by
  have hl := (hm.odd_tile_bound hn ho he key ht).trans (Nat.mul_le_mul_left _ hk)
  exact (prediction_of_capacity hn ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hl 2)).trans
    (seven_arithmetic k hm'))).trans hr

end RankCompetition.NR01.Transfer
