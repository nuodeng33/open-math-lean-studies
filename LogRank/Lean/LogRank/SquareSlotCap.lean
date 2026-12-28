module

public import LogRank.SquareSlotColumns

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I : Type} [Fintype I] {n : ℕ} {u : I → ℝ} {ε C : ℝ}

theorem active_bound (h : ∀ i, 0 ≤ u i) (t : ℝ) :
    ((active (fun i => lowerBy t (u i))).card : ℝ) * t ≤ ∑ i, u i := by
  let S := active (fun i => lowerBy t (u i))
  have hh (i : I) (hi : i ∈ S) : t ≤ u i := by
    rw [active_iff] at hi
    exact (sub_pos.mp ((lt_max_iff.mp hi).resolve_left (lt_irrefl _))).le
  calc
    _ = ∑ _ ∈ S, t := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, u i := sum_le_sum hh
    _ ≤ _ := sum_le_univ_sum_of_nonneg h

/-- It suffices to control small coordinate subsets of the diagonalized
operator. The discarded part is charged to the energy on the full basis. -/
theorem layer_capped (hn : 0 < n) (q : Tape I n → ℝ) (hq : ∀ y, 0 ≤ q y)
    (hc : 0 < C) (he : 0 < ε) (hq' : (∑ y, q y) ≤ C)
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ 1)
    (h : ∀ S ⊆ active u, (S.card:ℝ)*ε^2 ≤ 2*C →
      (∑ y, if confined S y then q y else 0) ≤ (ε^2/2) * S.card) :
    ∑ y, (∏ j, u (y j))*q y ≤ ε^2*(1+∑ i, u i) := by
  let M := ∑ i, u i
  have hM : 0 ≤ M := sum_nonneg fun i _ => hu i
  let t := ε^2*(1+M)/(2*C)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*(2*C) = ε^2*(1+M) := div_mul_cancel₀ _ (by positivity)
  let v := fun i => lowerBy t (u i)
  have hv (i) : 0 ≤ v i := le_max_left _ _
  have hv' (i) : v i ≤ u i := max_le (hu _) (sub_le_self _ ht.le)
  have ha : active v ⊆ active u := fun i hi =>
    (active_iff _ _).mpr (((active_iff _ _).mp hi).trans_le (hv' i))
  have hsmall : ((active v).card:ℝ)*ε^2 ≤ 2*C := by
    have hw : ((active v).card:ℝ)*t ≤ M := active_bound hu t
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+M)
    rw [mul_assoc,← ht',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans (by nlinarith)
  let r := fun y : Tape I n => lowerBy t (∏ i, u (y i))
  have hs (S : Finset I) (hS : S ⊆ active v) :=
    h S (hS.trans ha) ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card hS)) (sq_nonneg _)).trans hsmall)
  have hw (y : Tape I n) (j) : r y ≤ v (y j) :=
    max_le_max le_rfl (sub_le_sub (tape_weight hu hb y j) le_rfl)
  have hl := layer_bound n hn (active v) q hq (ε^2/2) hs v hv (Subset.refl _) r hw _ le_rfl
  have h₁ (y) : (∏ j, u (y j))*q y ≤ r y*q y + t*q y := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (le_max_right _ _)) (hq y)
  refine (sum_le_sum fun y _ => h₁ y).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have h₂ : (∑ i, v i) ≤ M := sum_le_sum fun i _ => hv' i
  have h₃ := hl.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  apply (add_le_add h₃ (mul_le_mul_of_nonneg_left hq' ht.le)).trans
  change _ ≤ ε^2*(1+M)
  nlinarith [sq_nonneg ε]

end LogRank.Square
