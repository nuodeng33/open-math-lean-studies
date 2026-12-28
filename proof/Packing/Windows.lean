module

public import Packing.Obstruction

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open ReverseBounds MeasureTheory

variable {S D I : Finset ℕ} {B m u : ℕ} {f : ℕ → ℝ → ℝ}

def Covered (B : ℕ) (D I : Finset ℕ) :=
  ∀ x ∈ I, ∃ y ∈ D, y < x ∧ x ≤ 2^B*y

def mark (B y : ℕ) := band (level y-2) (level y+B)
def cover (B : ℕ) (D : Finset ℕ) (t : ℝ) := ∑ y ∈ D, mark B y t

lemma level_pow (B : ℕ) : level (2^B) = B := by
  induction B with
  | zero => simp [level]
  | succ B ih => rw [pow_succ,level_mul (by positivity) (by decide),ih,level_two,Nat.cast_succ]

lemma cover_int (B : ℕ) (D : Finset ℕ) : Integrable (cover B D) :=
  integrable_finsetSum D (fun _ _ => band_integrable ..)

lemma cover_size (B : ℕ) (D : Finset ℕ) :
    (∫ t, cover B D t) = (D.card:ℝ)*(B+2) := by
  have eq (y : ℕ) : (∫ t, mark B y t) = (B:ℝ)+2 := by
    unfold mark
    rw [band_area (by linarith [Nat.cast_nonneg (α := ℝ) B])]
    ring
  unfold cover
  rw [integral_finsetSum D (fun y _ => (show Integrable (mark B y) volume from band_integrable (level y-2) (level y+B))),
    Finset.sum_congr rfl (fun y _ => eq y),Finset.sum_const,nsmul_eq_mul]

lemma cover_pos (B : ℕ) (D : Finset ℕ) (t : ℝ) : 0 ≤ cover B D t :=
  Finset.sum_nonneg (fun _ _ => (band_bounds ..).1)

lemma covered_one (c : Covered B D I) (hist : Histogram 1 m S f) (inc : I ⊆ S)
    {t : ℝ} (nonzero : total I f t ≠ 0) : 1 ≤ cover B D t := by
  obtain ⟨x,hx,hit⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  obtain ⟨y,hy,small,big⟩ := c x hx
  have yp : 0 < y := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at big
    omega
  have lo := level_lt yp small
  have hi := level_le (yp.trans small) big
  rw [level_mul (by positivity) yp,level_pow] at hi
  obtain ⟨left,right⟩ := density_window (hist.valid _ (inc hx)) hit
  have eq : mark B y t = 1 := band_one (by linarith) (by linarith)
  exact eq.symm.le.trans (Finset.single_le_sum (f := fun j => mark B j t)
    (fun _ _ => (band_bounds ..).1) hy)

end
end MultiplicationBudget.Packing
