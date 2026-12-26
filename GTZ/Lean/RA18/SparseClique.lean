module

public import RA18.SparseCliqueNormalize
import Mathlib.Tactic.Linarith

/-! In a real strict-budget obstruction, every group of r+1 labels
contains an r-subset with a strictly negative slack direction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset ι}

namespace Clique

private theorem unit_rows (hc : T.card = r+1) (hf : Floor A w T)
    (ho : Obstructed A w) (hg : ∀ x, gap A w T x = sq x) :
    ∀ i ∈ T, sq (A i) = 1 := by
  classical
  intro i hi
  have hu := hf i hi (A i)
  rw [hg] at hu
  change (A i ⬝ᵥ A i)^2 ≤ sq (A i) at hu
  rw [← sq_dot] at hu
  apply le_antisymm (by nlinarith)
  obtain ⟨x,hx,hl⟩ := ho (T.erase i) (by rw [card_erase_of_mem hi,hc,Nat.add_sub_cancel])
  have hpos : 0 < sq x :=
    lt_of_le_of_ne (sq_nonnegative _) (Ne.symm fun hz => hx ((sq_zero_iff x).mp hz))
  have he := hg x
  rw [gap,← sum_erase_add _ _ hi] at he
  unfold gap at hl
  have hle : sq x ≤ ((A *ᵥ x) i)^2 := by linarith only [he,hl]
  have hcs : ((A *ᵥ x) i)^2 ≤ sq (A i) * sq x :=
    sum_mul_sq_le_sq_mul_sq univ (A i) x
  exact le_of_mul_le_mul_right ((one_mul (sq x)).trans_le (hle.trans hcs)) hpos

theorem lower (hc : T.card = r+1) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ho : Obstructed A w) (hf : Floor A w T) :
    1 ≤ ∑ i, w i := by
  have hT : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨B,hB,hf',ho',hg⟩ := normalize hT ha hw hf ho
  have hb : Covers B T := by
    intro x hx
    have hu := hg x
    unfold gap at hu
    exact hu.symm.trans_lt (sub_lt_self _ (cost_pos hB hw hx))
  exact normalized hc hb (unit_rows hc hf' ho' hg) hg ho' hw

end Clique

/-- No r+1 labels have all their r-subsets tight. This uses no minimality
or independence assumption on row outer products. -/
theorem missing_deletion [DecidableEq ι] (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : ∑ i, w i < 1) (ho : Obstructed A w)
    (hc : T.card = r+1) :
    ∃ i ∈ T, ∃ x : Fin r → ℝ, gap A w (T.erase i) x < 0 := by
  by_contra! hn
  apply ht.not_ge
  apply Clique.lower hc ha hw ho
  intro i hi x
  have he := hn i hi x
  rw [gap,← sum_erase_add _ _ hi]
  unfold gap at he
  linarith only [he]

end RA18.Weight
