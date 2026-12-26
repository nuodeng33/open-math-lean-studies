module

public import Fourteen.AffineIntegral

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-! A rank-five integral product whose support has just one extra bit. -/

namespace Repair

def columns : Fin 14 → Fin 5 → ℤ :=
  ![![2, 1, 2, -6, -14],
    ![1, 1, 0, -3, -1],
    ![0, 0, 1, 0, 0],
    ![3, 1, 2, -5, -15],
    ![1, 0, 1, 14, -7],
    ![1, 1, 2, -11, -9],
    ![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![3, 1, 6, 11, -27],
    ![0, 0, 1, -4, 3],
    ![1, 0, 0, -1, 1],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1],
    ![0, 1, 4, -16, -4]]

def tests : Fin 20 → Fin 5 → ℤ :=
  ![![1, 0, 6, 0, 1],
    ![0, 4, 8, 1, 1],
    ![5, 0, 12, 1, 2],
    ![1, 72, 0, 3, 4],
    ![5, 44, 0, 2, 3],
    ![5, 64, 0, 3, 4],
    ![2, 34, 5, 1, 3],
    ![0, 18, 1, 1, 1],
    ![5, 0, 2, 0, 1],
    ![0, 1, 7, 0, 1],
    ![3, 0, 4, 1, 0],
    ![1, 2, 4, 1, 0],
    ![0, 0, 1, 0, 0],
    ![0, 75, 0, 3, 4],
    ![0, 43, 0, 1, 2],
    ![0, 1, 0, 0, 0],
    ![7, 6, 0, 0, 1],
    ![1, 0, 0, 0, 0],
    ![0, 71, 7, 2, 5],
    ![7, 0, 1, 0, 1]]

def dot (f : Fin 20) (i : Fin 14) : ℤ := Integral.product (tests f) (columns i)

def cost (f : Fin 20) (i : Fin 14) : ℤ := if f = 16 ∧ i = 13 then 2 else 0

set_option maxHeartbeats 1500000 in
private theorem certified :
    ∀ f i, Integral.correct (onFace f i) (dot f i) (cost f i) = true := by decide

def p (i : Fin 14) : Vec := fun k ↦ columns i k

def L (f : Fin 20) : Form := Integral.form (tests f)

theorem point_mem (K : Subfield ℝ) (i k) : p i k ∈ K := K.intCast_mem _

theorem eval (f : Fin 20) (i : Fin 14) : L f (p i) = (dot f i : ℝ) :=
  Integral.eval _ _

theorem repaired (f : Fin 20) (i : Fin 14) :
    if onFace f i then L f (p i) - cost f i = 0 else 0 < L f (p i) - cost f i :=
  Integral.checked (a := tests f) (b := columns i) (certified f i)

theorem extra : L 16 (p 13) = 2 := by
  rw [eval, show dot 16 13 = 2 by decide]
  norm_num

theorem other (f : Fin 20) (hf : f ≠ 16) (i : Fin 14) :
    if onFace f i then L f (p i) = 0 else 0 < L f (p i) := by
  simpa [cost, hf] using repaired f i

end Repair
end Fourteen
