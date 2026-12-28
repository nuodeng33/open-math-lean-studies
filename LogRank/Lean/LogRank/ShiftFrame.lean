module

public import LogRank.SubspaceFrame
public import LogRank.SpaceCalculus
public import LogRank.PredictionTransfer

/-! The fixed subspace under one sampling map has a two-point leverage bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


/-- For each column the multiset of images is uniform. The individual maps
need not be permutations. -/
def Uniform (T : I → Y → Y) : Prop :=
  ∀ (y : Y) (w : Y → ℝ),
    (Fintype.card Y:ℝ) * (∑ i, w (T i y)) = (Fintype.card I:ℝ) * ∑ z, w z

def Centered (U : Angle.Functions Y) : Prop :=
  ∀ w ∈ U, ∑ y, w y = 0

def fixed (U : Angle.Functions Y) (t : Y → Y) : Angle.Functions Y :=
  U ⊓ LinearMap.ker (LinearMap.funLeft ℝ ℝ t - LinearMap.id)

omit [Fintype Y] in
theorem fixed_iff {U : Angle.Functions Y} {t : Y → Y} {w : Y → ℝ} :
    w ∈ fixed U t ↔ w ∈ U ∧ ∀ y, w (t y) = w y := by
  rw [fixed,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  exact and_congr_right fun _ => funext_iff

variable {U : Angle.Functions Y}

theorem columns (F : Angle.Frame U) {w : Y → ℝ} (hw : w ∈ U) (y : Y) :
    F.op.col y ⬝ᵥ w = w y := by
  change (F.opᵀ *ᵥ w) y = _
  rw [F.trans,F.fix hw]

theorem diag_eq (F : Angle.Frame U) (y : Y) : F.op y y = F.lev y := rfl

theorem fixed_lev (F : Angle.Frame U) (t : Y → Y)
    (Q : Angle.Frame (fixed U t)) (y : Y) :
    4 * Q.lev y ≤ F.lev y + F.lev (t y) + 2 * F.op y (t y) := by
  obtain ⟨hu,he⟩ := fixed_iff.mp (Q.member y)
  have ha := columns F hu y
  have hb := columns F hu (t y)
  rw [he] at hb
  have hc := columns F (F.member (t y)) y
  have hh := Angle.nn (F.op.col y + F.op.col (t y) - (2:ℝ) • Q.op.col y)
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (Q.op.col y) (F.op.col y),dotProduct_comm (Q.op.col y) (F.op.col (t y)),
    dotProduct_comm (F.op.col (t y)) (F.op.col y),F.len,Q.len,ha,hb,hc] at hh
  change 0 ≤ _ at hh
  simp only [col_apply,diag_eq] at hh
  linarith only [hh]

end LogRank.Translates
