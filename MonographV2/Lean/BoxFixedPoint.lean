import FixedPointTheorems.apply_cubical_sperner
import Mathlib.Tactic

/-! Transfer the unit-cube fixed point theorem to a nondegenerate
axis-parallel box. Both coordinate maps are defined on the ambient space. -/
open Set
namespace ChapterSixVolume
noncomputable section

variable {n : ℕ}

def RealBox (lo hi : Fin n → ℝ) : Set (Fin n → ℝ) := Set.Icc lo hi

theorem interval_box_fixed_point {lo hi : Fin n → ℝ} (hw : ∀ i, lo i < hi i)
    (f : (Fin n → ℝ) → Fin n → ℝ) (hf : Continuous f)
    (hm : MapsTo f (RealBox lo hi) (RealBox lo hi)) :
    ∃ x ∈ RealBox lo hi, f x = x := by
  let toBox (x : Fin n → ℝ) (i : Fin n) := lo i + (hi i - lo i) * x i
  let toUnit (y : Fin n → ℝ) (i : Fin n) := (y i - lo i) / (hi i - lo i)
  have width (i : Fin n) : 0 < hi i - lo i := sub_pos.mpr (hw i)
  have hBox (x : @unit_cube n) : toBox x.val ∈ RealBox lo hi := by
    constructor
    · intro i
      exact le_add_of_nonneg_right (mul_nonneg (width i).le (x.property.1 i))
    · intro i
      calc
        toBox x.val i ≤ lo i + (hi i - lo i) * 1 :=
          by
            have hle : x.val i ≤ 1 := x.property.2 i
            unfold toBox
            linarith [mul_le_mul_of_nonneg_left hle (width i).le]
        _ = hi i := by ring
  have hUnit (y : Fin n → ℝ) (hy : y ∈ RealBox lo hi) : toUnit y ∈ @unit_cube n := by
    constructor
    · intro i
      exact div_nonneg (sub_nonneg.mpr (hy.1 i)) (width i).le
    · intro i
      exact (div_le_one (width i)).mpr (by linarith [show y i ≤ hi i from hy.2 i])
  have hInv (y : Fin n → ℝ) : toBox (toUnit y) = y := by
    funext i
    dsimp only [toBox, toUnit]
    rw [mul_div_cancel₀ _ (width i).ne']
    ring
  let g : C(@unit_cube n, @unit_cube n) :=
    ⟨fun x => ⟨toUnit (f (toBox x.val)), hUnit _ (hm (hBox x))⟩, by
      have hc : Continuous toBox := by
        unfold toBox
        fun_prop
      have hd : Continuous toUnit := by
        unfold toUnit
        fun_prop
      exact (hd.comp (hf.comp (hc.comp continuous_subtypeVal))).subtype_mk _⟩
  obtain ⟨x, hx⟩ := fixed_point_unit_cube g
  refine ⟨toBox x.val, hBox x, ?_⟩
  have hy : toUnit (f (toBox x.val)) = x.val := congrArg Subtype.val hx
  exact (hInv _).symm.trans (congrArg toBox hy)

#print axioms interval_box_fixed_point
end
end ChapterSixVolume
