module

public import LogRank.StatePickMixture

/-! The covariance used for row selection. Its dimension is bounded by the rank of the actual data. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X}

omit [Fintype X] [Fintype Z] in
def rows (z : Matrix X Z ℝ) (T : Finset X) : Matrix ↥T Z ℝ := z.submatrix Subtype.val id

def avg (z : Matrix X Z ℝ) (T : Finset X) :=
  (T.card:ℝ)⁻¹ • ((rows z T)ᵀ * rows z T)

omit [Fintype X] [Fintype Z] in
theorem avg_psd (z : Matrix X Z ℝ) (T : Finset X) : (avg z T).PosSemidef :=
  (transpose_pos _).smul (by positivity)

def view (z : Matrix X Z ℝ) (T : Finset X) := see (avg_psd z T)

omit [Fintype X] in
theorem avg_bounded (hz : ∀ x, z x ⬝ᵥ z x ≤ 1) (T : Finset X) :
    (avg z T).trace ≤ 1 := by
  by_cases h : T.Nonempty
  · have ht : 0 < (T.card:ℝ) := by exact_mod_cast h.card_pos
    rw [avg,trace_smul,smul_eq_mul,inv_mul_le_iff₀ ht,mul_one,trace_mul_comm,← mass,mass_sum]
    apply le_trans (b := ∑ _ : ↥T, (1:ℝ))
    · refine sum_le_sum fun x _ => ?_
      simpa only [rows,submatrix_apply,id_eq,sq,dotProduct] using hz x.val
    simp
  simp [not_nonempty_iff_eq_empty.mp h,avg]

omit [Fintype X] in
theorem avg_rank (z : Matrix X Z ℝ) (T : Finset X) : (avg z T).rank ≤ z.rank := by
  rw [avg,← Matrix.smul_mul]
  exact (rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _)

omit [Fintype X] [Fintype Z] in
theorem avg_entry (z : Matrix X Z ℝ) (T : Finset X) (a b : Z) :
    ((T.card:ℝ) • avg z T) a b = ∑ i ∈ T, z i a*z i b := by
  by_cases h : T.Nonempty
  · rw [avg,smul_inv_smul₀ (by exact_mod_cast h.card_pos.ne' : (T.card:ℝ) ≠ 0),
      Matrix.mul_apply,← Finset.sum_attach T]
    rfl
  simp [not_nonempty_iff_eq_empty.mp h]

omit [Fintype X] in
theorem avg_cut (z : Matrix X Z ℝ) (hs : S ⊆ T) :
    S.card * mass ((view z S).rt - (view z T).rt) ≤
    S.card * (view z S).val + (T\S).card * (view z (T\S)).val - T.card * (view z T).val := by
  apply View.mixture _ _ _ (by positivity) (by positivity)
  · ext i j
    simp only [Matrix.add_apply,avg_entry]
    rw [add_comm]; exact sum_sdiff hs
  · rw [add_comm]; exact_mod_cast card_sdiff_add_card_eq_card hs

end LogRank.StatePick
