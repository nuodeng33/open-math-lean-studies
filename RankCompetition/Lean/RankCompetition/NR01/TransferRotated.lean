module

public import RankCompetition.NR01.TransferUnit

/-! Real coordinates relative to a fixed boundary point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd

variable {n r : ℕ} [NeZero n] {p : Pair n r}

def radial (p : Pair n r) (x : LiftVertices p) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  -(p.project x.val).re • (Complex.reCLM.toLinearMap.comp p.project) -
    (p.project x.val).im • (Complex.imCLM.toLinearMap.comp p.project)

def lateral (p : Pair n r) (x : LiftVertices p) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  -(p.project x.val).im • (Complex.reCLM.toLinearMap.comp p.project) +
    (p.project x.val).re • (Complex.imCLM.toLinearMap.comp p.project)

def coordA (p : Pair n r) (x y : LiftVertices p) := radial p x (y.val - x.val)

def coordB (p : Pair n r) (x y : LiftVertices p) := lateral p x (y.val - x.val)

lemma coordA_eq (p : Pair n r) (x y : LiftVertices p) :
    coordA p x y = -(p.project x.val).re * ((p.project y.val).re - (p.project x.val).re) -
      (p.project x.val).im * ((p.project y.val).im - (p.project x.val).im) := by
  rw [coordA]
  change -(p.project x.val).re * (p.project (y.val-x.val)).re -
    (p.project x.val).im * (p.project (y.val-x.val)).im = _
  rw [map_sub,Complex.sub_re,Complex.sub_im]

lemma coordB_eq (p : Pair n r) (x y : LiftVertices p) :
    coordB p x y = -(p.project x.val).im * ((p.project y.val).re - (p.project x.val).re) +
      (p.project x.val).re * ((p.project y.val).im - (p.project x.val).im) := by
  rw [coordB]
  change -(p.project x.val).im * (p.project (y.val-x.val)).re +
    (p.project x.val).re * (p.project (y.val-x.val)).im = _
  rw [map_sub,Complex.sub_re,Complex.sub_im]

lemma coord_deficit {x : LiftVertices p} (hx : deficit p x = 0) (y : LiftVertices p) :
    2 * coordA p x y - (coordA p x y)^2 - (coordB p x y)^2 = deficit p y := by
  rw [coordA_eq,coordB_eq]
  unfold deficit at hx ⊢
  linear_combination (((p.project y.val).re - (p.project x.val).re)^2 +
    ((p.project y.val).im - (p.project x.val).im)^2 - 1) * hx

lemma coord_same {x y z : LiftVertices p} (hx : deficit p x = 0)
    (ha : coordA p x y = coordA p x z) (hb : coordB p x y = coordB p x z) :
    p.project y.val = p.project z.val := by
  rw [coordA_eq,coordA_eq] at ha
  rw [coordB_eq,coordB_eq] at hb
  unfold deficit at hx
  apply Complex.ext
  · linear_combination -(p.project x.val).re * ha - (p.project x.val).im * hb +
      ((p.project y.val).re - (p.project z.val).re) * hx
  linear_combination -(p.project x.val).im * ha + (p.project x.val).re * hb +
    ((p.project y.val).im - (p.project z.val).im) * hx

end RankCompetition.NR01.Transfer
