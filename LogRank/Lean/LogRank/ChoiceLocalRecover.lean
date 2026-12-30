module

public import LogRank.ChoiceLocalTrace

/-! Renormalize the nuclear deviation by the positive fraction of retained indices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

variable [Fintype X] [Fintype I] [Fintype D] {U : Finset X}
  {P : Matrix ↥U I ℝ}

omit [Fintype X] [Fintype I] [Fintype D] in
theorem pad_signal (a : X → D → ℝ) (P : Matrix ↥U I ℝ) :
    signal a (pad U P) = pad U (signal (fun i : ↥U => a i.val) P) := by
  ext i j
  by_cases h : i ∈ U <;> simp [SlotMix.signal,pad,h]

theorem unpad (a : X → D → ℝ) (hp : ∀ i, P i ⬝ᵥ P i = 1)
    (ht : 0 < ChoiceWeight.total (pad U P))
    (hd : deviation a (pad U P) ≤ ChoiceWeight.total (pad U P)/4) :
    deviation (fun i : ↥U => a i.val) P ≤ 1/4 := by
  have hu := positive hp ht
  rw [trace_eq hp] at ht hd
  let V := density (signal (fun i : ↥U => a i.val) P) - white D ⊗ₖ density P
  have hh : density (signal a (pad U P)) - white D ⊗ₖ density (pad U P) =
      PairLaw.prob U • V := by
    rw [pad_signal,pad_density hu,pad_density hu]
    ext i j
    simp only [V,Matrix.smul_apply,Matrix.sub_apply,Matrix.kroneckerMap_apply,smul_eq_mul]
    ring
  rw [SlotMix.deviation,hh] at hd
  have he := nuclear_smul (PairLaw.prob U • V) (inv_nonneg.mpr ht.le)
  rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ht.le)).trans_eq
    (by rw [← mul_div_assoc,inv_mul_cancel₀ ht.ne']))

end LogRank.ChoiceLocal
