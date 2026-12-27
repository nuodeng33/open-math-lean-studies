module

public import Fourteen.ThirteenBasic
public import Fourteen.AffineIntegral

/-!
# Integral repair of the thirteen-column table

At parameter one half the unique exceptional slack of the primitive integral
representatives is one, at row 3 and column W (index 12).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Thirteen.Repair

open Fourteen

def columns : Fin 13 → Fin 5 → ℤ :=
  ![![2, 1, 2, 1, -6],
    ![2, 2, 0, 4, -5],
    ![0, 0, 1, 0, 0],
    ![3, 1, 2, 2, -6],
    ![1, 0, 1, 0, 1],
    ![6, 6, 12, 4, -27],
    ![1, 0, 0, 3, 0],
    ![0, 1, 0, 1, 0],
    ![6, 2, 12, 0, -11],
    ![0, 0, 1, 4, -1],
    ![0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0],
    ![0, 3, 12, 1, -9]]

def tests : Fin 21 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![-21, 167, 1, 7, 20],
    ![0, -6, 1, 6, 0],
    ![150, -3, 38, 3, 50],
    ![-7, 25, 3, 7, 4],
    ![0, 4, 1, 0, 1],
    ![-1, -3, 1, 3, 0],
    ![-1, -1, 1, 1, 0],
    ![0, 10, 7, 0, 4],
    ![2, -3, 4, 3, 2],
    ![3, 2, 2, 0, 2],
    ![-1, 25, 0, 1, 4],
    ![2, 5, 0, 3, 2],
    ![17, 35, 0, 3, 12],
    ![-3, 1, 3, 1, 0],
    ![5, 0, 2, 0, 2],
    ![-3, 31, 0, 1, 4],
    ![-6, 51, 0, 2, 6]]

def dot (f : Fin 21) (i : Fin 13) : ℤ := Integral.product (tests f) (columns i)

def cost (f : Fin 21) (i : Fin 13) : ℤ := if f = 3 ∧ i = 12 then 1 else 0

set_option maxHeartbeats 1500000 in
private theorem certified :
    ∀ f i, Integral.correct (Thirteen.onFace f i) (dot f i) (cost f i) = true := by decide

def p (i : Fin 13) : Vec := fun k ↦ columns i k

def L (f : Fin 21) : Form := Integral.form (tests f)

theorem point_mem (K : Subfield ℝ) (i k) : p i k ∈ K := K.intCast_mem _

theorem eval (f : Fin 21) (i : Fin 13) : L f (p i) = (dot f i : ℝ) :=
  Integral.eval _ _

theorem repaired (f : Fin 21) (i : Fin 13) :
    if Thirteen.onFace f i then L f (p i) - cost f i = 0 else 0 < L f (p i) - cost f i :=
  Integral.checked (a := tests f) (b := columns i) (certified f i)

theorem extra : L 3 (p 12) = 1 := by
  rw [eval, show dot 3 12 = 1 by decide]
  norm_num

theorem other (f : Fin 21) (hf : f ≠ 3) (i : Fin 13) :
    if Thirteen.onFace f i then L f (p i) = 0 else 0 < L f (p i) := by
  simpa [cost, hf] using repaired f i

end Thirteen.Repair
