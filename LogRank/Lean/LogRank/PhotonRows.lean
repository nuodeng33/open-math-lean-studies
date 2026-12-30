module

public import LogRank.StatePickChoice
public import LogRank.PhotonDecode

/-! Row states on an arbitrary finite subpopulation, with separate tests for each answer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable [Fintype I]

structure Tests (f : X → Y → Bool) (z : Matrix X I ℝ) (q : ℝ) : Prop where
  unit : ∀ x, z x ⬝ᵥ z x = 1
  pass : ∀ y b, ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P * P = P ∧
    (∀ x, f x y = b → q ≤ z x ⬝ᵥ P *ᵥ z x) ∧ (∀ x, f x y ≠ b → P *ᵥ z x = 0)

theorem trace_one (hz : ∀ x, z x ⬝ᵥ z x = 1) (hs : S.Nonempty) :
    (avg z S).trace = 1 := by
  apply mul_left_cancel₀ (card_pos hs).ne'
  rw [← smul_eq_mul,← trace_smul, Matrix.trace]
  simp only [diag_apply,avg_entry]
  rw [sum_comm]
  change ∑ x ∈ S, z x ⬝ᵥ z x = _
  simp [hz]

theorem scaled_trace (z : Matrix X I ℝ) (S : Finset X) (P : Matrix I I ℝ) :
    (S.card:ℝ) * (avg z S * P).trace = ∑ x ∈ S, z x ⬝ᵥ P *ᵥ z x := by
  rw [← smul_eq_mul, ← trace_smul,← Matrix.smul_mul,trace_mul_comm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,avg_entry,Finset.mul_sum]
  conv_rhs => unfold dotProduct; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  change (∑ j, P i j * (z x j * z x i)) = z x i * (P *ᵥ z x) i
  rw [mulVec,dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem test_good (hs : S.Nonempty) (h : ∀ x ∈ S, q ≤ z x ⬝ᵥ P *ᵥ z x) :
    q ≤ (avg z S * P).trace := by
  apply le_of_mul_le_mul_left _ (card_pos hs)
  rw [scaled_trace]
  simpa using sum_le_sum (s := S) h

theorem test_zero (hsym : Pᵀ = P) (h : ∀ x ∈ S, P *ᵥ z x = 0) :
    avg z S * P = 0 := by
  have hv : rows z S * P = 0 := by
    ext i j
    change z i.val ⬝ᵥ P.col j = 0
    have he : P.col j = P j := congrArg (fun R => R j) hsym
    rw [he,dotProduct_comm]
    exact congrFun (h i.val i.property) j
  rw [avg,Matrix.smul_mul,Matrix.mul_assoc,hv,Matrix.mul_zero,smul_zero]

omit [Fintype I] in
theorem split_avg (z : Matrix X I ℝ) (hs : S ⊆ T) (ht : T.Nonempty) :
    avg z T = ((S.card:ℝ)/T.card) • avg z S +
      (1-(S.card:ℝ)/T.card) • avg z (T \ S) := by
  apply smul_right_injective _ (card_pos ht).ne'
  have hd : (T.card:ℝ) * (1-(S.card:ℝ)/T.card) = (T \ S).card := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (card_pos ht).ne',card_sdiff_of_subset hs,
      Nat.cast_sub (card_le_card hs)]
  dsimp only
  rw [smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ (card_pos ht).ne',hd]
  ext i j
  rw [Matrix.add_apply,avg_entry,avg_entry,avg_entry,add_comm,sum_sdiff hs]

end LogRank.Photon
