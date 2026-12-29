module

public import LogRank.WeavePeel
public import LogRank.RankDesignChart
public import LogRank.ProductRateProtocol

/-! A single choice of unit vectors from real bit rank generates every mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {b₀ : Y → I → ℝ}


def power (a : X → I → ℝ) (m : ℕ) : Matrix X (Fin m → I) ℝ :=
  Matrix.of fun i p => ∏ j, a i (p j)

theorem power_dot (a : X → I → ℝ) (m : ℕ) (i j : X) :
    power a m i ⬝ᵥ power a m j = (a i ⬝ᵥ a j)^m := by
  calc
    _ = ∏ _ : Fin m, ∑ k, a i k * a j k := by
      rw [Fintype.prod_sum]
      simp only [power,of_apply,dotProduct,← prod_mul_distrib]
    _ = _ := by simp only [prod_const,card_univ,Fintype.card_fin,dotProduct]

theorem power_norm (ha : ∀ i, a i ⬝ᵥ a i = 1) (m : ℕ) (i : X) :
    power a m i ⬝ᵥ power a m i = 1 := by rw [power_dot,ha,one_pow]

theorem power_rank [Fintype X] (a : X → I → ℝ) (m : ℕ)
    (hd : Fintype.card I ≤ r+2) : (power a m).rank ≤ (r+2)^m := by
  apply (rank_le_card_width _).trans
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left hd m

theorem pair_chart [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (h : (commMatrix f).rank ≤ r) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (b₀ : Y → I → ℝ),
      Fintype.card I ≤ r+2 ∧ UnitPair a b₀ (√(r+1:ℝ))⁻¹ ∧
      ∀ i y, a i ⬝ᵥ b₀ y = Paths.signed f i y / √(r+1:ℝ) := by
  cases isEmpty_or_nonempty Y with
  | inl hy =>
    exact ⟨Unit,inferInstance,fun _ _ => 1,fun y => isEmptyElim y,
      by simp,⟨by simp [dotProduct],fun y => isEmptyElim y,fun _ y => isEmptyElim y⟩,
      fun _ y => isEmptyElim y⟩
  | inr hy =>
    obtain ⟨I,_,u,v,hd,hu,hv,he⟩ := RankDesign.chart_tight f h
    refine ⟨I,inferInstance,u,v,hd,⟨hu,hv,?_⟩,he⟩
    intro i y
    rw [he,div_pow,Angle.sign_square,one_div,inv_pow]

end LogRank.Weave
