module

public import LogRank.ColumnCostCut

/-! The row dictionary may have unbounded rank. The trace in each column is averaged before projections are chosen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Moment
variable [Fintype I] {A : Y → Matrix I Z ℝ} {L : ℕ}

def loss (A : Y → Matrix I Z ℝ) (k : ℕ) (v : Z → ℝ) :=
  univ.filter fun y => 1/16 < k*test (A y) v

theorem count_loss (A : Y → Matrix I Z ℝ) (k : ℕ) (v : Z → ℝ) :
    ((loss A k v).card:ℝ) ≤ 16*k*(v ⬝ᵥ (∑ y, (A y)ᵀ*A y) *ᵥ v) := by
  rw [Matrix.sum_mulVec,dotProduct_sum]
  have he : (∑ _y ∈ loss A k v, (1:ℝ)) ≤ ∑ y, 16*k*test (A y) v := by
    refine le_trans (b := ∑ y ∈ loss A k v, 16*k*test (A y) v) ?_ ?_
    · refine sum_le_sum fun y hy => ?_
      linarith only [(mem_filter.mp hy).2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => mul_nonneg (by positivity) (test_nonneg _ _))
  simpa only [test_cov,← Finset.mul_sum,sum_const,nsmul_eq_mul,mul_one] using he

theorem compress [Nonempty Y] (hk : 0 < k) (hl : 0 < L)
    (hm : 16*(k:ℝ)*L*(∑ y, mass (A y)) ≤ Fintype.card Y*(2:ℝ)^h) :
    ∃ P : Matrix Z Z ℝ, Pᵀ = P ∧ P*P = P ∧ P.rank ≤ 2^h ∧
      ∀ v : Z → ℝ, v ⬝ᵥ v ≤ 1 → L * (loss A k (v-P *ᵥ v)).card ≤ Fintype.card Y := by
  let M := ∑ y, (A y)ᵀ*A y
  have ht : M.trace = ∑ y, mass (A y) := by
    unfold M
    rw [Matrix.trace_sum]
    exact sum_congr rfl fun i _ => trace_mul_comm _ _
  have hp : M.PosSemidef := posSemidef_sum _ fun _ _ => transpose_pos _
  let e := (Fintype.card Y:ℝ)/(16*k*L)
  have hY : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast Fintype.card_pos
  have he : 0 < e := by unfold e; positivity
  have hc : (16*(k:ℝ)*L)*e = Fintype.card Y := mul_div_cancel₀ _ (by positivity)
  obtain ⟨P,h₀,h₁,ha,hb⟩ := cut hp he
  refine ⟨P,h₀,h₁,?_,?_⟩
  · have hv := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16*(k:ℝ)*L)
    rw [ht,← mul_assoc,hc] at hv
    exact_mod_cast le_of_mul_le_mul_left (hv.trans hm) hY
  intro v hv
  have hs := (hb v).trans (mul_le_of_le_one_right he.le hv)
  have ht' := mul_le_mul_of_nonneg_left ((count_loss A k (v-P *ᵥ v)).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))) (Nat.cast_nonneg (α := ℝ) L)
  rw [← mul_assoc,mul_comm (L:ℝ) (16*(k:ℝ)),hc] at ht'
  exact_mod_cast ht'

end LogRank.ColumnCost
