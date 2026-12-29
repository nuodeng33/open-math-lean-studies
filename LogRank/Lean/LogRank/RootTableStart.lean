module

public import LogRank.RootTableSignal

/-! Use pivot coordinates on the original real sign table with a one-dimensional mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

open Angle
theorem initial [Nonempty X] (hr : (commMatrix f).rank ≤ r) (u : ℕ) :
    ∃ z : Matrix Y (Fin (Paths.signed f).rank) ℝ, Realizes f u z univ ∧
      (∀ y, z y ⬝ᵥ z y ≤ ((r:ℝ)+1)^2) := by
  obtain ⟨l,v,hl,hv,he⟩ := bit_chart f
  let a := √((r:ℝ)+1)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hsq : a^2 = (r:ℝ)+1 := Real.sq_sqrt (by positivity)
  have h : ((bitMatrix f).rank:ℝ) ≤ r := by exact_mod_cast hr
  let C : Matrix X (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let D := Matrix.of fun x => a⁻¹ • l x
  refine ⟨Matrix.of fun y => a • v y,
    ⟨Fin 1,Fin (Paths.signed f).rank,inferInstance,inferInstance,
      C,D,fun _ => 1,?_,?_,?_,?_,?_⟩,?_⟩
  · have hu := rank_le_card_width C
    rw [Fintype.card_fin] at hu
    exact hu.trans (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  · intro x
    simp [dotProduct,C]
  · intro i
    change (a⁻¹ • l i) ⬝ᵥ (a⁻¹ • l i) ≤ 1
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
      inv_mul_le_iff₀ (by positivity),mul_one,hsq]
    exact (hl _).trans (by gcongr)
  · intro w
    simp [Moment.test]
  · intro y _ x i
    change ((1 : Matrix _ _ ℝ) *ᵥ (a • v y)) ⬝ᵥ (a⁻¹ • l i) = _
    rw [one_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      mul_inv_cancel_left₀ ha.ne',dotProduct_comm,he]
    simp [dotProduct,C]
  intro y
  change (a • v y) ⬝ᵥ (a • v y) ≤ _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,hsq,pow_two]
  exact mul_le_mul_of_nonneg_left ((hv y).trans (by gcongr)) (by positivity)

end LogRank.RootTable
