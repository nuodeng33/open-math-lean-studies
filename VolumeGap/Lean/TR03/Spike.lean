module

public import TR03.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of a positive precision with its rank-m coordinate projection.
The choice of orientation is arbitrary and fixed before picking coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k m : ℕ} {l : ι → ℝ}

def mask (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0

def bump (S : Finset ι) (t : ℝ) (i : ι) := mask S i + t

omit [Fintype ι] in
theorem bump_pos (S : Finset ι) {t : ℝ} (ht : 0 < t) : Positive (bump S t) := by
  intro i
  unfold bump mask
  split <;> linarith

theorem elem_mask (S : Finset ι) (j : ℕ) :
    elem univ j (mask S) = (S.card.choose j : ℝ) := by
  unfold elem
  rw [← sum_subset (powersetCard_mono (subset_univ S)) (f := fun I => ∏ i ∈ I, mask S i) ?_]
  · have h (I : Finset ι) (hi : I ∈ powersetCard j S) : ∏ i ∈ I, mask S i = 1 :=
      prod_eq_one fun i hm => ite_eq_left ((mem_powersetCard.mp hi).1 hm)
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  intro I hi hn
  have hs : ¬ I ⊆ S := fun h =>
    hn (mem_powersetCard.mpr ⟨h,(mem_powersetCard.mp hi).2⟩)
  obtain ⟨i,hI,hS⟩ := not_subset.mp hs
  exact prod_eq_zero hI (ite_eq_right hS)

theorem mask_projection (S : Finset ι) (V : Ortho ι) :
    Projection (gram (mask S) V) := by
  have hd : diagonal (mask S) * diagonal (mask S) = diagonal (mask S) := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    unfold mask
    split <;> simp
  unfold gram
  constructor
  · rw [transpose_mul,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.val,orth',Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal (mask S)),hd]

theorem mask_trace (S : Finset ι) (V : Ortho ι) :
    (gram (mask S) V).trace = S.card := by
  rw [gram,trace_mul_cycle,orth',Matrix.one_mul,trace_diagonal]
  simp [mask]

theorem mask_mass (S : Finset ι) (V : Ortho ι) :
    0 < layer S.card (gram (mask S) V) := by
  refine layer_pos_of_sum one_pos ?_
  unfold minor
  rw [sum_minors _ _ (card_le_univ S), elem_mask,Nat.choose_self,Nat.cast_one]

/-- Any positive precision that dominates the rank-m mask admits a
choice with inverse trace at most 2m(k+2)/3. -/
theorem precision_cap (hl : Positive l) (S : Finset ι) (hs : S.card = m + 2)
    (hn : k+(m+2) = Fintype.card ι) (hd : ∀ i, mask S i ≤ l i) :
    3*x k (recip l) ≤ 2 * (k+2 : ℝ) * (m+2 : ℝ) := by
  obtain ⟨V,hV⟩ := (le_x_compl (recip_pos hl) hn _).mp le_rfl
  rw [recip_recip] at hV
  have hp := mask_projection S V
  have ht : (gram (mask S) V).trace = (m : ℝ)+2 := by
    rw [mask_trace,hs,Nat.cast_add,Nat.cast_ofNat]
  have hs' := mask_mass S V
  rw [hs] at hs'
  have hx := dominated_mixed hp.psd (gram_pos hl V) (gram_order hd V) _ hV
  have hy := projection_estimate hp ht hn
  apply le_of_mul_le_mul_right _ hs'
  linarith only [hx,hy]

theorem spike_cap (S : Finset ι) (hs : S.card = m + 2)
    (hn : k+(m+2) = Fintype.card ι) {t : ℝ} (ht : 0 < t) :
    3*x k (recip (bump S t)) ≤ 2 * (k+2 : ℝ) * (m+2 : ℝ) :=
  precision_cap (bump_pos S ht) S hs hn fun _ => le_add_of_nonneg_right ht.le

end TR03
