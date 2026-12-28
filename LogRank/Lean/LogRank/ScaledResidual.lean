module

public import LogRank.ScaledMove
public import LogRank.ChargedRanks
public import LogRank.JetDampAdvance

/-! The residual from a scaled split vanishes and has no greater mass or list rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


open Moment

def remnant (z : X → Z → ℝ) (R : X → Square.Op Z d) (b : ℕ)
    (P : X → Y → Matrix (Key Z d) I ℝ) (x : X) (y : Y) :=
  let M := J Z d * spread (damp Z d 2 * P x y)
  M - E (d := d) (widen ((2:ℝ) • z) R (liftSize b)) x * M

variable {R : X → Square.Op Z d} {P : X → Y → Matrix (Key Z d) I ℝ}

omit [Fintype I] in
theorem remnant_zero (x : X) (y : Y) :
    E (d := d) (widen ((2:ℝ) • z) R (liftSize b)) x * remnant z R b P x y = 0 :=
  Square.advance_zero ((2:ℝ) • z) R (liftSize b) x _

theorem remnant_mass (x : X) (y : Y) :
    Angle.mass (remnant z R b P x y) ≤ Angle.mass (P x y) := by
  let p := J Z d * spread (damp Z d 2 * P x y)
  let z' := widen ((2:ℝ) • z) R (liftSize b)
  have hr : Contractive (1-E (d := d) z' x) := by
    intro v
    rw [Moment.test,sub_mulVec,one_mulVec]
    exact proj_residual (E_symm _ _) (E_idem _ _) _
  have hu := adv_mass_left hr p
  rw [Matrix.sub_mul,Matrix.one_mul] at hu
  exact hu.trans ((adv_mass_left (J_contractive Z d) _).trans (damp_spread_mass _))

theorem spanBound.remnant_rank (h : spanBound P r) :
    spanBound (remnant z R b P) r := by
  intro x
  let Q (y : Y) := damp Z d 2 * P x y
  have he := listRank_residual Q (J Z d)
    (E (d := d) (widen ((2:ℝ) • z) R (liftSize b)) x) (fun _ => 1)
  simp only [one_smul] at he
  exact he.trans ((listRank_matrix _ (P x)).trans (h x))

end LogRank.Rounds
