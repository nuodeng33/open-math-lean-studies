module

public import LogRank.ExchangeWeighted

/-! Dimension-free insertion estimate with squared site charges. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}

variable {p : Inputs A B J O → ℝ}


theorem pull_price (q : (J × (B → J)) × I → ℝ) (b : B) :
    q ⬝ᵥ pull (some b) q ≤ en q := by
  have h := pair_linear 1 q (pull (some b) q)
  have he : en (pull (some b) q) = en q := pull_pair _ _ _
  rw [he] at h
  linarith only [h]

theorem ordinary_bound (h : ∀ a, Bounds (C a) (c a)) (hp : SymInput p) :
    energy C p ≤ Fintype.card A * ((1+(Fintype.card B:ℝ))*en p) := by
  rw [energy,div_le_iff₀ (by positivity),mul_comm _ ((Fintype.card B:ℝ)+1)]
  simp only [orbit_energy (symmetric_emit _ hp),← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [add_mul,one_mul,← nsmul_eq_mul,← card_univ,← sum_const]
  exact add_le_add (emit_norm h p a)
    (sum_le_sum fun b _ => (pull_price _ b).trans (emit_norm h p a))

/-- The charge of a position is quadratic. The input need only be symmetric
in the retained positions. No hypothesis on the relative sizes of the two sets. -/
theorem square_bound (h : ∀ a, Bounds (C a) (c a)) (hp : SymInput p) :
    energy C p ≤ (2*Fintype.card A+(Fintype.card B:ℝ)*(1+loadSq c))*en p := by
  rcases le_total (loadSq c) (Fintype.card A) with hs|hs
  · have hs₀ := load_nn c
    have ht := weighted h hp (show 0 ≤ 1+loadSq c by positivity)
    have hu := total_bound h hp
    have hm := Nat.cast_nonneg (α := ℝ) (Fintype.card A)
    have hv := mul_le_mul_of_nonneg_right (hs.trans (show (Fintype.card A:ℝ) ≤
      2*Fintype.card A by linarith only [hm])) (en_nn p)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 + loadSq c)
    linarith only [ht,hu,hv]
  apply (ordinary_bound h hp).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (en_nn p)
  have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (Fintype.card B))
  linarith only [hh,Nat.cast_nonneg (α := ℝ) (Fintype.card A),
    Nat.cast_nonneg (α := ℝ) (Fintype.card B)]

end LogRank.Exchange
