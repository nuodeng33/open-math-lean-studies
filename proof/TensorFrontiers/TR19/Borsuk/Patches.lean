module

public import TensorFrontiers.TR19.Borsuk.Mesh
public import Mathlib.Data.Fin.VecNotation

/-! Signed coordinate simplices lie in midpoint-closed patches of a fixed compact annulus. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

def shell : Set Space := Metric.closedBall 0 1 ∩ {x | 1/4 ≤ ‖x‖}

theorem shell_compact : IsCompact shell :=
  (isCompact_closedBall (0 : Space) 1).inter_right
    (isClosed_le continuous_const continuous_norm)

theorem shell_ne_zero {x : Space} (hx : x ∈ shell) : x ≠ 0 := by
  have h : (1/4 : ℝ) ≤ ‖x‖ := hx.2
  rintro rfl
  norm_num at h

abbrev Signs := Fin 4 → Bool

def height (s : Signs) (x : Space) : ℝ :=
  ∑ i, if s i then x i else -x i

def patch (s : Signs) : Set Space := Metric.closedBall 0 1 ∩ {x | height s x = 1}

theorem patch_shell (s : Signs) : patch s ⊆ shell := by
  intro x hx
  refine ⟨hx.1,?_⟩
  have hp : height s x ≤ ∑ _i : Fin 4, ‖x‖ := by
    apply Finset.sum_le_sum
    intro i _
    have hi := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hi
    split
    · exact (le_abs_self _).trans hi
    exact (neg_le_abs _).trans hi
  have he : height s x = 1 := hx.2
  simp [he] at hp
  change (1/4 : ℝ) ≤ ‖x‖
  linarith

theorem patch_mid (s : Signs) : MidClosed (patch s) := by
  intro x hx y hy
  refine ⟨ball_mid 0 1 x hx.1 y hy.1,?_⟩
  have ex : height s x = 1 := hx.2
  have ey : height s y = 1 := hy.2
  change height s (mid x y) = 1
  calc
    _ = (height s x + height s y) / 2 := by
      unfold height
      rw [← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold mid
      split <;> ring
    _ = 1 := by rw [ex,ey]; norm_num

def axis (i : Fin 4) : Space := Pi.single i 1

def point (s : Signs) (i : Fin 4) : Space := if s i then axis i else -axis i

theorem point_mem (s : Signs) (i : Fin 4) : point s i ∈ patch s := by
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    have ha : ‖axis i‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      simp only [axis,Pi.single_apply]
      split <;> simp
    unfold point
    split <;> simpa using ha
  change height s (point s i) = 1
  unfold height
  rw [Finset.sum_eq_single i]
  · cases he : s i <;> simp [point,he,axis]
  · intro j _ hji
    simp only [point,axis]
    split_ifs <;> simp [hji]
  simp

theorem patch_mesh {s : Signs} {l : List Space}
    (h : ∀ x ∈ l, x ∈ patch s) : Mesh (patch s) 2 l := by
  refine ⟨h,?_⟩
  intro x hx y hy
  have hu := Metric.mem_closedBall.mp (h _ hx).1
  have hv := Metric.mem_closedBall.mp (h _ hy).1
  rw [dist_comm y 0] at hv
  linarith [dist_triangle x 0 y]

end TensorFrontiers.TR19.Borsuk
