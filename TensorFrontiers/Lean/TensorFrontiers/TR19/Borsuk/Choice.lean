module

public import TensorFrontiers.TR19.Borsuk.Fan

/-! An odd function with no zero provides a consistent signed labeling on small simplices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

abbrev Target := Fin 3 → ℝ

def largest (x : Target) : Fin 3 :=
  Classical.choose (Finset.exists_max_image Finset.univ x Finset.univ_nonempty)

theorem largest_ge (x : Target) (i : Fin 3) : x i ≤ x (largest x) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ x Finset.univ_nonempty)).2 i (Finset.mem_univ i)

def index (x : Target) : Fin 3 := largest (fun i => |x i|)

theorem index_neg (x : Target) : index (-x) = index x := by
  simp [index]

theorem index_norm (x : Target) : |x (index x)| = ‖x‖ := by
  apply le_antisymm
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm x (index x)
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact largest_ge (fun i => |x i|) i

def sign (x : ℝ) : Bit := if 0 < x then 1 else 0

def label (x : Target) : Label := (index x, sign (x (index x)))

theorem label_neg (x : Target) (hx : x ≠ 0) :
    label (-x) = flip (label x) := by
  have hp : 0 < |x (index x)| := (index_norm x).symm ▸ norm_pos_iff.mpr hx
  have hn := abs_pos.mp hp
  simp only [label,index_neg,Pi.neg_apply,flip,sign]
  rcases lt_or_gt_of_ne hn with h|h
  · simp [h,not_lt_of_ge h.le]
  simp [h,not_lt_of_ge h.le]

theorem sign_eq {x y : ℝ} (h : |x-y| < |x|) : sign x = sign y := by
  have hh := abs_lt.mp h
  unfold sign
  cases le_total 0 x with
  | inl hx =>
    rw [abs_of_nonneg hx] at hh
    rw [ite_eq_left (by linarith : 0 < x),ite_eq_left (by linarith : 0 < y)]
  | inr hx =>
    rw [abs_of_nonpos hx] at hh
    rw [ite_eq_right (by linarith : ¬ 0 < x),ite_eq_right (by linarith : ¬ 0 < y)]

theorem label_compatible (x y : Target) (h : dist x y < ‖x‖) :
    Compatible (label x) (label y) := by
  intro e
  change index x = index y at e
  have he := (dist_le_pi_dist x y (index x)).trans_lt h
  rw [Real.dist_eq,← index_norm x] at he
  unfold label
  rw [← e,sign_eq he]

end TensorFrontiers.TR19.Borsuk
