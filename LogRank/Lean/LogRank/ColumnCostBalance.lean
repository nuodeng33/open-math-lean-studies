module

public import LogRank.ColumnCostClash

/-! The order is fixed. First compress the column dictionaries, next freeze a row set, and only then pick the test and its two populations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable [Fintype I] {f : X → Y → Bool} {z : Matrix X Z ℝ} {P : Matrix Z Z ℝ}
  {A : Y → Matrix I Z ℝ} {G : X → Finset Y} {S T U : Finset X} {a p j : ℕ}

open Abundant

omit [Fintype X] [Fintype Y] in
theorem kept_rank (z : Matrix X Z ℝ) (P : Matrix Z Z ℝ) : (kept z P).rank ≤ P.rank := by
  have h : kept z P = z * Pᵀ := by
    ext i j
    simp only [kept,of_apply,mulVec,dotProduct,Matrix.mul_apply,transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  exact (rank_mul_le_right _ _).trans_eq (rank_transpose _)

theorem obstruction [Nonempty X] [Nonempty Y] (hb : Balanced (Function.swap f) (2^p) a)
    (hl : Signal f z A G k) (hk : 0 < k) (hz : ∀ x, z x ⬝ᵥ z x ≤ 1)
    (hc : Fintype.card X ≤ 2^d*S.card)
    (hp : ∀ x ∈ S, Fintype.card Y ≤ 2^q*(G x).card)
    (hq : q+2 ≤ n) (ha : a ≤ 2^n) (hv : q ≤ p)
    (hh : d+128*(1+(n+1))*k*(h+1) ≤ p)
    (hm : 16*(k:ℝ)*scale q n*(∑ y, mass (A y)) ≤ Fintype.card Y*(2:ℝ)^h) :
    False := by
  obtain ⟨P,h₁,h₂,hr,ht⟩ := compress (A := A) hk (show 0 < scale q n by
    unfold scale; positivity) hm
  have hn : ∀ x, kept z P x ⬝ᵥ kept z P x ≤ 1 := fun x =>
    (Jet.proj_contractive h₁ h₂ (z x)).trans (hz x)
  have he : -(view (kept z P) S).val ≤ (h:ℝ)+1 := by
    have h₀ := (view (kept z P) S).lower (avg_bounded hn _)
      ((avg_rank _ _).trans ((kept_rank _ _).trans hr))
    linarith only [h₀]
  have hS := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hc))
  obtain ⟨T,hT,hu,hw,hk'⟩ := choose_set hn hS hk he (n+1)
  have hs : Fintype.card X ≤ 2^p*T.card :=
    (chain hc hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh))
  have hj (w : Bool) := (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide : 0 < 2) hv))).trans
      (hb.few hs w).le
  exact clash hu hk' hl (fun x hx => hp x (hT hx)) (fun x _ => ht _ (hz x)) hj hq ha

end LogRank.ColumnCost
