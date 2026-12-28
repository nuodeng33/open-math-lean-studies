module

public import LogRank.GradeMove
public import LogRank.GradeBudget

/-! Subtract the projected part of the exposed split, preserving the rank budget and zero evaluations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

def remain (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Square.Op Z d) (S : ℝ)
    (P : X → Y → Matrix (Key Z d) I ℝ) (x : X) (y : Y) :=
  let V := J Z d * divide γ β (P x y)
  V - E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x * V

variable {S : ℝ}

omit [Fintype I] in
theorem remain_zero (x : X) (y : Y) :
    E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x *
      remain w G z γ β R S P x y = 0 := by
  unfold remain
  rw [Matrix.mul_sub,← Matrix.mul_assoc _ (E₀ _ _ _ _),E₀_idem,sub_self]

theorem remain_mass (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (x : X) (y : Y) :
    Angle.mass (remain w G z γ β R S P x y) ≤ Angle.mass (P x y) := by
  let V := J Z d * divide γ β (P x y)
  let Q := E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x
  have hr : Contractive (1-Q) := by
    intro v
    rw [test,sub_mulVec,one_mulVec]
    exact proj_residual (E₀_symm ..) (E₀_idem ..) _
  have hu := adv_mass_left hr V
  rw [Matrix.sub_mul,Matrix.one_mul] at hu
  exact hu.trans ((adv_mass_left (J_contractive Z d) _).trans (divide_mass γ β hγ hβ _))

theorem remain_rank (hp : spanBound P r) : spanBound (remain w G z γ β R S P) r := by
  intro x
  let Q := E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x
  have he := listRank_matrix (1-Q) (fun y => J Z d * divide γ β (P x y))
  simp only [Matrix.sub_mul,Matrix.one_mul] at he
  exact he.trans ((listRank_matrix (J Z d) (fun y => divide γ β (P x y))).trans
    ((divide_rank γ β (P x)).trans (hp x)))

omit [Fintype I] in
theorem ordinary_zero (x : X) (y : Y) (he : E₀ (d := d) w G z x * P x y = 0) :
    E (d := d) z x * P x y = 0 := by
  have hh : E₀ (d := d) w G z x * E z x = E z x := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    exact E₀_fix w G z x (space_le w G z x (E_mem z x v))
  have hu : E (d := d) z x * E₀ w G z x = E z x := by
    simpa only [transpose_mul,E₀_symm,E_symm] using congrArg transpose hh
  rw [← hu,Matrix.mul_assoc,he,Matrix.mul_zero]

end LogRank.Grade
