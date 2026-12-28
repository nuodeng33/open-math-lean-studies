import WindowSpectrum
import WindowCore

open Module
open scoped Classical
noncomputable section
namespace OrderWindow

variable {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A block of the distinct nonzero spectral size is enough. No semisimplicity. -/
theorem trace_window {f : End K V} (hn : ¬ IsNilpotent f) {b : ℕ} (hb : 0 < b) :
    ∃ j < (active f).card, LinearMap.trace K V (f^(b+j)) ≠ 0 := by
  have h₀ : (0 : K) ∉ active f := Finset.notMem_erase _ _
  obtain ⟨x,hx⟩ := active_nonempty hn
  have hz : (multiplicity f x : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (weight_ne (Finset.mem_of_mem_erase hx))
  obtain ⟨j,hj,hw⟩ := visible (active f) h₀ (fun x => (multiplicity f x : K))
    b ⟨x,hx,hz⟩
  exact ⟨j,hj, by rw [positive_power f (by omega : 0 < b+j)]; exact hw⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def modes (A : Matrix ι ι K) : ℕ := (active (Matrix.toLinAlgEquiv' A)).card

theorem modes_le (A : Matrix ι ι K) : modes A ≤ Fintype.card ι := by
  have hb := card_bound (Matrix.toLinAlgEquiv' A)
  rw [Module.finrank_pi] at hb
  exact hb

theorem matrix_window {A : Matrix ι ι K} (hn : ¬ IsNilpotent A) {b : ℕ} (hb : 0 < b) :
    ∃ j < modes A, (A^(b+j)).trace ≠ 0 := by
  have he : ¬ IsNilpotent (Matrix.toLinAlgEquiv' A) := by
    rintro ⟨i,h⟩
    apply hn
    refine ⟨i, Matrix.toLinAlgEquiv'.injective ?_⟩
    rw [map_pow, map_zero]
    exact h
  obtain ⟨j,hj,hw⟩ := trace_window he hb
  refine ⟨j,hj,?_⟩
  rw [← map_pow] at hw
  rw [← Matrix.trace_mulVecLin_eq]
  exact hw

theorem late_window {A : Matrix ι ι K} (hn : ¬ IsNilpotent A)
    {q : ℕ} (hq : modes A ≤ q) :
    ∃ t, 1 ≤ t ∧ t ≤ q ∧ q < t + modes A ∧ (A^t).trace ≠ 0 := by
  obtain ⟨j,hj,hv⟩ := matrix_window hn (Nat.succ_pos (q-modes A))
  exact ⟨q-modes A+1+j, by omega, by omega, by omega, hv⟩

/-- Input: a nonzero top coefficient at order t costs at least (2t-1)D
    in the entire prefix. The result is uniform in the chosen lift. -/
theorem pole_window {A : Matrix ι ι K} (hn : ¬ IsNilpotent A)
    {q D b : ℕ} (hq : modes A ≤ q)
    (hw : ∀ t, 1 ≤ t → t ≤ q → (A^t).trace ≠ 0 → (2*t-1)*D ≤ b) :
    (2*(q-modes A)+1)*D ≤ b := by
  obtain ⟨t,ht,hq',hz,h⟩ := late_window hn hq
  exact (Nat.mul_le_mul_right _ (by omega : 2*(q-modes A)+1 ≤ 2*t-1)).trans
    (hw t ht hq' h)

theorem pole_dimension {A : Matrix ι ι K} (hn : ¬ IsNilpotent A)
    {q D b : ℕ} (hq : Fintype.card ι ≤ q)
    (hw : ∀ t, 1 ≤ t → t ≤ q → (A^t).trace ≠ 0 → (2*t-1)*D ≤ b) :
    (2*(q-Fintype.card ι)+1)*D ≤ b := by
  have h := modes_le A
  refine le_trans (Nat.mul_le_mul_right D ?_) (pole_window hn (h.trans hq) hw)
  omega

end OrderWindow
end
