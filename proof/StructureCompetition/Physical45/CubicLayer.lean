module

public import StructureCompetition.Physical45.Center

/-! NIL-PHYSICAL-44. The low cubic layer of the derivative retains exactly the coefficient coming from X⁴. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

namespace Center

variable (y : Center)

def lift (i : Fin 10) : ℝ[X] := y.t^i.val * X^3

def proj (i : Fin 10) : ℝ[X] →ₗ[ℝ] ℝ := entry y.a y.b y.c (4*i.val+3)

lemma proj_lift (i j : Fin 10) : y.proj i (y.lift j) = if i = j then 1 else 0 := by
  rw [proj,lift,t,entry_block _ _ _ _ _ _ (by decide) (by omega)]
  simp only [add_left_inj,mul_right_inj' (by decide : (4:ℕ) ≠ 0),Fin.val_inj]

lemma proj_origin (i : Fin 10) : y.proj i y.origin = 0 := by
  have ht : y.t^11 = row y.t 44 := by norm_num [row]
  rw [proj,origin,ht,y.free_expand]
  simp only [t,map_add,map_smul,entry_row _ _ _ _ (show 44 < 45 by decide),
    entry_row _ _ _ _ (show 0 < 45 by decide),entry_row _ _ _ _ (show 1 < 45 by decide),
    entry_row _ _ _ _ (show 2 < 45 by decide),entry_row _ _ _ _ (show 4 < 45 by decide)]
  simp [show 4*i.val+3 ≠ 44 by omega,show 4*i.val+3 ≠ 1 by omega,
    show 4*i.val+3 ≠ 2 by omega,show 4*i.val+3 ≠ 4 by omega]

lemma derivative_rows : derivative y.origin =
    (44:ℝ) • row y.t 43 + (22*y.a) • row y.t 41 + (11*y.b) • row y.t 40 +
      y.e₁ • row y.t 0 + (2*y.e₂) • row y.t 1 + (4*y.e₄) • row y.t 3 := by
  rw [origin,map_add,derivative_pow]
  have dt : derivative y.t = 4*X^3 + C (2*y.a)*X + C y.b := by
    norm_num [t,quartic,derivative_pow,map_ofNat]
    ring
  rw [dt]
  norm_num [free,row,smul_eq_C_mul,derivative_pow,map_ofNat]
  ring

lemma proj_derivative (i : Fin 10) :
    y.proj i (derivative y.origin) = if i = 0 then 4*y.e₄ else 0 := by
  rw [y.derivative_rows,proj]
  simp only [t,map_add,map_smul,entry_row _ _ _ _ (show 43 < 45 by decide),
    entry_row _ _ _ _ (show 41 < 45 by decide),entry_row _ _ _ _ (show 40 < 45 by decide),
    entry_row _ _ _ _ (show 0 < 45 by decide),entry_row _ _ _ _ (show 1 < 45 by decide),
    entry_row _ _ _ _ (show 3 < 45 by decide)]
  simp [show 4*i.val+3 ≠ 43 by omega,show 4*i.val+3 ≠ 41 by omega,
    show 4*i.val+3 ≠ 40 by omega,
    show 4*i.val+3 ≠ 1 by omega]

end Center

end
end StructureCompetition.Physical45
