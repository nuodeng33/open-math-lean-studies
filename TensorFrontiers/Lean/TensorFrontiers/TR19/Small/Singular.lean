module

public import TensorFrontiers.TR19.Small.Linear
public import TensorFrontiers.TR19.Small.Sector

/-! Every singular alternating product gains two units over the unconstrained pair bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small


open Five

variable {b c : ℕ}

theorem singular_pair {A B : Matrix (Fin b) (Fin c) ℝ} (hb : b % 2 = 0)
    (h : PencilBound (lin A) (lin B)) {v : Fin b → ℝ} (hv : v ≠ 0)
    (hx : cross A B *ᵥ v = 0) :
    matSq A + matSq B ≤ c + (b : ℝ) - 2 := by
  let z : Vec b := WithLp.toLp 2 v
  let C := alternating (lin A) (lin B)
  have hz : z ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
  have he : ∀ x, C z x = 0 := by
    intro x
    have he := cross_pair A B x z
    have h₀ : C x z = 0 := he.symm.trans (by rw [show z.ofLp = v from rfl,hx,dotProduct_zero])
    exact (alternating_alt _ _).isRefl x z h₀
  obtain ⟨W,hw,ho⟩ := radical_subspace (alternating_alt _ _) hz he
  have hm := restrict_bound h (standard b) W
    (fun x hx' y hy' => sub_eq_zero.mp (ho x hx' y hy'))
  rw [matrix_energy A (standard b),matrix_energy B (standard b)]
  apply le_trans hm
  have hd := W.finrank_add_finrank_orthogonal
  rw [finrank_vec] at hw hd ⊢
  have hdim : 2 * finrank ℝ Wᗮ + 2 ≤ b := by omega
  have hh : 2 * (finrank ℝ Wᗮ : ℝ) + 2 ≤ b := by exact_mod_cast hdim
  linarith only [hh]

end TensorFrontiers.TR19.Small
