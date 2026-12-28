module

public import LogRank.GradeTest

/-! A single switched split preserves the list rank and factors through a contractive test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
variable (γ β : ℝ)

def sample (P : Matrix (Key Z d) I ℝ) :=
  F₀ w G (γ • β • z) x * spun (divide γ β P)

theorem sample_mass [Fintype I] (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (P : Matrix (Key Z d) I ℝ) : Angle.mass (sample w G z x γ β P) ≤ Angle.mass P :=
  (adv_mass_left (F₀_short w G (γ • β • z) x) _).trans
    ((spun_mass _).trans_le (divide_mass γ β hγ hβ P))

theorem sample_rank [Fintype I] (P : Y → Matrix (Key Z d) I ℝ) :
    listRank (fun y => flat (sample w G z x γ β (P y))) ≤ listRank (fun y => flat (P y)) := by
  apply (listRank_matrix (F₀ w G (γ • β • z) x) (fun y => spun (divide γ β (P y)))).trans
  exact (listRank_spun (fun y => divide γ β (P y))).trans (divide_rank γ β P)

theorem sample_kron (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ)
    (a : Key Z d) (l : L) (i : I) :
    (kronecker (F₀ w G (γ • β • z) x) C *ᵥ (skewCut Z d γ β)ᵀ *ᵥ P.col i) (a,l) =
    (F₀ (d := d) w G (γ • β • z) x * spun (C * divide γ β P)) a (l,i) := by
  change (∑ t : Key Z d × Key Z d, F₀ w G (γ • β • z) x a t.1 * C l t.2 *
    ((skewCut Z d γ β)ᵀ * P) t i) = _
  rw [Fintype.sum_prod_type,Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [spun_apply]
  conv_rhs => rw [Matrix.mul_apply,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem sample_stack [Fintype I] (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ) :
    sample w G z x γ β P * (stack C I)ᵀ =
      F₀ w G (γ • β • z) x * spun (C * divide γ β P) := by
  rw [sample,Matrix.mul_assoc,adv_spun_stack]

theorem sample_fit [Fintype I] (C : Matrix L (Key Z d) ℝ) (P : Matrix (Key Z d) I ℝ)
    (he : E₀ (d := d) w G z x * P = 0) :
    flat (sample w G z x γ β P * (stack C I)ᵀ) =
    (advBlock (base w G z x γ β C) I)ᵀ *ᵥ flat P := by
  funext ⟨a,l,i⟩
  have hv : E₀ w G z x *ᵥ P.col i = 0 := by
    change (E₀ (d := d) w G z x * P).col i = 0
    rw [he]
    rfl
  rw [sample_stack,adv_block_trans,base_trans w G z x γ β _ _ hv,sample_kron]
  rfl

end LogRank.Grade
