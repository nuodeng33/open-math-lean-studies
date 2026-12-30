module

public import LogRank.BrookChainStep
public import LogRank.ArcBandOrthogonal
public import LogRank.ExchangeTurn

/-! Ordinary and reverse factorizations through a fixed singular frame. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {I J L T : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T]
    {m n h : ℕ}


structure ChainBound (K : Matrix I I ℝ) (A : Matrix I (I × J) ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  forward : Cost A (a^2)
  backward : ∃ H : Matrix I (J × I) ℝ,
    Exchange.turn (Kᵀ * A) = K * H ∧ Cost H (a^2)

namespace ChainBound

variable {K : Matrix I I ℝ} {A B : Matrix I (I × J) ℝ} {a b : ℝ}

theorem identity_cost (I : Type) [Fintype I] : Cost (1 : Matrix I I ℝ) 1 := by
  intro x
  rw [one_mulVec,one_mul]

theorem permuted_cost {U : Matrix I J ℝ} (e : L ≃ J) (h : Cost U a) :
    Cost (U.submatrix id e) a := by
  intro x
  rw [submatrix_mulVec_equiv, Function.comp_id]
  exact (h _).trans_eq (congrArg (a * ·) (en_vec_equiv e.symm x))

theorem scaled_cost {U : Matrix I J ℝ} (t : ℝ) (h : Cost U (a^2)) :
    Cost (t • U) ((|t| * a)^2) := by
  intro x
  rw [smul_mulVec, en_factor, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)

theorem null_cost (I J : Type) [Fintype I] [Fintype J] (a : ℝ) :
    Cost (0 : Matrix I J ℝ) (a^2) := by
  intro x
  rw [zero_mulVec, show en (0 : I → ℝ) = 0 by simp [en]]
  exact mul_nonneg (sq_nonneg _) (en_nn _)

theorem trivial_frame (ha : 0 ≤ a) (h : Cost A (a^2)) :
    ChainBound 0 A a := by
  refine ⟨ha,h,0,?_,null_cost _ _ _⟩
  rw [transpose_zero, Matrix.zero_mul, Matrix.zero_mul]
  rfl

theorem zero (K : Matrix I I ℝ) (J : Type) [Fintype J] :
    ChainBound K (0 : Matrix I (I × J) ℝ) 0 := by
  refine ⟨le_refl _,null_cost _ _ _,0,?_,null_cost _ _ _⟩
  rw [Matrix.mul_zero, Matrix.mul_zero]
  rfl

theorem mono (h : ChainBound K A a) (hab : a ≤ b) : ChainBound K A b := by
  have hp := pow_le_pow_left₀ h.nn hab 2
  obtain ⟨H,he,hc⟩ := h.backward
  exact ⟨h.nn.trans hab, h.forward.weaken hp, H, he, hc.weaken hp⟩

theorem add (h : ChainBound K A a) (g : ChainBound K B b) : ChainBound K (A+B) (a+b) := by
  obtain ⟨H,he,hc⟩ := h.backward
  obtain ⟨G,ge,gc⟩ := g.backward
  refine ⟨add_nonneg h.nn g.nn, Arc.cost_add_sq h.nn g.nn h.forward g.forward, H+G,
    ?_, Arc.cost_add_sq h.nn g.nn hc gc⟩
  rw [Matrix.mul_add, Matrix.mul_add, ← he, ← ge]
  rfl

theorem smul (h : ChainBound K A a) (t : ℝ) : ChainBound K (t • A) (|t| * a) := by
  obtain ⟨H,he,hc⟩ := h.backward
  refine ⟨mul_nonneg (abs_nonneg _) h.nn, scaled_cost t h.forward, t • H, ?_, scaled_cost t hc⟩
  rw [Matrix.mul_smul, Matrix.mul_smul, ← he]
  rfl

theorem neg (h : ChainBound K A a) : ChainBound K (-A) a := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using h.smul (-1)

theorem sum {U : Type} (s : Finset U) {F : U → Matrix I (I × J) ℝ} {f : U → ℝ}
    (h : ∀ i, ChainBound K (F i) (f i)) :
    ChainBound K (∑ i ∈ s, F i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero K J
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i).add ih

end ChainBound

end LogRank.Square.Fast.Brook
