module

public import TensorFrontiers.TR19.Hopf.Mesh

/-! Compact annuli and the signed coordinate faces of a cross-polytope. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

variable {n : ℕ}

def shell (n : ℕ) : Set (Point n) :=
  Metric.closedBall 0 1 ∩ {x | 1 ≤ (n:ℝ)*‖x‖}

theorem shell_compact (n : ℕ) : IsCompact (shell n) :=
  (isCompact_closedBall (0 : Point n) 1).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_norm))

theorem shell_ne_zero {x : Point n} (hx : x ∈ shell n) : x ≠ 0 := by
  have h : 1 ≤ (n:ℝ)*‖x‖ := hx.2
  rintro rfl
  norm_num at h

abbrev Signs := ℕ → Bool

def height (s : Signs) (x : Point n) : ℝ :=
  ∑ i, if s i.val then x i else -x i

def patch (n : ℕ) (s : Signs) : Set (Point n) :=
  Metric.closedBall 0 1 ∩ {x | height s x = 1}

theorem patch_shell (s : Signs) : patch n s ⊆ shell n := by
  intro x hx
  refine ⟨hx.1,?_⟩
  have hp : height s x ≤ ∑ _i : Fin n, ‖x‖ := by
    apply Finset.sum_le_sum
    intro i _
    have hi := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hi
    split
    · exact (le_abs_self _).trans hi
    exact (neg_le_abs _).trans hi
  have he : height s x = 1 := hx.2
  change 1 ≤ (n:ℝ) * ‖x‖
  simpa [he] using hp

theorem patch_mid (s : Signs) : MidClosed (patch n s) := by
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

def axis (n i : ℕ) : Point n := fun j => if j.val = i then 1 else 0

def point (n : ℕ) (s : Signs) (i : ℕ) : Point n := if s i then axis n i else -axis n i

theorem point_mem (s : Signs) {i : ℕ} (hi : i < n) : point n s i ∈ patch n s := by
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    have ha : ‖axis n i‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      unfold axis
      split <;> simp
    unfold point
    split <;> simpa using ha
  change height s (point n s i) = 1
  unfold height
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin n)]
  · cases he : s i <;> simp [point,he,axis]
  · intro j _ hji
    have hn : j.val ≠ i := fun h => hji (Fin.ext h)
    simp only [point]
    split_ifs <;> simp [axis,hn]
  simp

theorem shell_nonempty (hn : 0 < n) : (shell n).Nonempty :=
  ⟨_,patch_shell _ (point_mem (fun _ => true) hn)⟩

theorem patch_mesh {s : Signs} {l : List (Point n)}
    (h : ∀ x ∈ l, x ∈ patch n s) : Mesh (patch n s) 2 l := by
  refine ⟨h,?_⟩
  intro x hx y hy
  have hu := Metric.mem_closedBall.mp (h _ hx).1
  have hv := Metric.mem_closedBall.mp (h _ hy).1
  rw [dist_comm y 0] at hv
  linarith [dist_triangle x 0 y]

end TensorFrontiers.TR19.Hopf
