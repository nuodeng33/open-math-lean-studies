module

public import Fourteen.AffineIntegral

/-!
# A common affine chart for the integral models

The chart places the height `100 (q₁ + q₂ + q₃) + u + v` first and keeps the original
first four coordinates. Normalization then divides every slack by the same positive
height for its column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.AffineChart

def den (z : Integral.Row) : ℤ := 100 * (z 0 + z 1 + z 2) + z 3 + z 4

def height (z : Vec) : ℝ := 100 * (z 0 + z 1 + z 2) + z 3 + z 4

lemma height_pos (z : Integral.Row) (hz : 0 < den z) :
    0 < height (fun k ↦ (z k : ℝ)) := by
  have he : height (fun k ↦ (z k : ℝ)) = (den z : ℝ) := by simp [height, den]
  rw [he]
  exact Int.cast_pos.mpr hz

def normalize (z : Vec) : Point := fun k ↦ z k.castSucc / height z

lemma normalize_mem (K : Subfield ℝ) (z : Vec) (hz : ∀ k, z k ∈ K) (i) :
    normalize z i ∈ K := by
  refine K.div_mem (hz _) ?_
  exact K.add_mem (K.add_mem
    (K.mul_mem (show (100 : ℝ) ∈ K by norm_num)
      (K.add_mem (K.add_mem (hz 0) (hz 1)) (hz 2))) (hz 3)) (hz 4)

private def chart (z : Vec) : Vec := Fin.cons (height z) (fun k : Fin 4 ↦ z k.castSucc)

def undo : Vec →ₗ[ℝ] Vec where
  toFun z := ![z 1, z 2, z 3, z 4, z 0 - 100 * (z 1 + z 2 + z 3) - z 4]
  map_add' x y := by
    funext k
    fin_cases k <;> simp
    ring
  map_smul' a x := by
    funext k
    fin_cases k <;> simp
    ring

private lemma undo_chart (z : Vec) : undo (chart z) = z := by
  funext k
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · change height z - 100 * (z 0 + z 1 + z 2) - z 3 = z 4
    unfold height
    ring

private lemma normalized (z : Vec) (hz : 0 < height z) :
    hom (normalize z) = (height z)⁻¹ • chart z := by
  funext k
  cases k using Fin.cases with
  | zero => exact (inv_mul_cancel₀ hz.ne').symm
  | succ j =>
    change z j.castSucc / height z = (height z)⁻¹ * z j.castSucc
    rw [div_eq_mul_inv, mul_comm]

lemma eval (F : Form) (z : Vec) (hz : 0 < height z) :
    (F.comp undo) (hom (normalize z)) = (height z)⁻¹ * F z := by
  rw [normalized z hz, LinearMap.comp_apply, map_smul, undo_chart, map_smul, smul_eq_mul]

lemma keep {F : Form} {z : Vec} {b : Bool} (hz : 0 < height z)
    (h : if b then F z = 0 else 0 < F z) :
    if b then (F.comp undo) (hom (normalize z)) = 0 else 0 < (F.comp undo) (hom (normalize z)) := by
  rw [eval F z hz]
  split
  · next he => rw [ite_eq_left he] at h; rw [h, mul_zero]
  · next he => rw [ite_eq_right he] at h; exact mul_pos (inv_pos.mpr hz) h

end Fourteen.AffineChart
