module

public import LogRank.ChoiceLocalCross

/-! Charge exceptions to the true mask rank. A missing word gets zero weight and costs no additional rank. -/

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

open JointAddress
variable [Fintype D] [Nonempty D] [Fintype I]
  {R : Finset (SlotTable.Input m D)} {P : Matrix ↥R I ℝ} {x : Fin m}

def inc (R : Finset (SlotTable.Input m D)) (x : Fin m) :
    ↥(sectionAt R x) → ↥R := fun w => ⟨(x,w.val),in_section w.property⟩

def padded (P : Matrix ↥R I ℝ) (x : Fin m) :=
  pad (sectionAt R x) (P.submatrix (inc R x) id)

def exceptions (P : Matrix ↥R I ℝ) (M : ℝ) (x : Fin m) :=
  univ.filter fun y => ¬ Easy M (padded P x) y

theorem small_list (hM : 4 ≤ Real.log M) (hm : 32768 ≤ M)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hr : P.rank ≤ 2^k) (hx : x ∈ large R 5) :
    ((exceptions P M x).card:ℝ) * Real.log M ≤ 2^22*(1+(k:ℝ)) := by
  have h (i : sectionAt R x) : P.submatrix (inc R x) id i ⬝ᵥ P.submatrix (inc R x) id i = 1 :=
    hp (inc R x i)
  refine ChoiceWeight.count hM hm (pad_cap h)
    ((pad_rank _).trans ((rank_submatrix_le _ _ _).trans hr)) ?_
  rw [padded,trace_eq h,PairLaw.prob,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
  exact_mod_cast (mem_filter.mp hx).2

end LogRank.ChoiceLocal
