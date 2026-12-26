module

public import RA18.Model
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A perturbation in the norm of real operators. Maximizing the
trace pairing supplies an orthogonal polar factor even at singular blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace RA18
variable {m r : ℕ}

def frames (m r : ℕ) := {A : Frame m r | Aᵀ * A = 1}

theorem unit_bound {A : Frame m r} (h : A ∈ frames m r) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  change ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ≤ (1 : ℝ) * ‖u‖
  rw [one_mul,norm_coord,isometry_sq h]
  exact (norm_coord u.ofLp).symm.le

theorem compact_frames (m r : ℕ) : IsCompact (frames m r) := by
  refine (isCompact_closedBall (0 : Frame m r) 1).of_isClosed_subset ?_ ?_
  · exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  · intro A hA
    rw [Metric.mem_closedBall,dist_zero_right]
    exact unit_bound hA

private def reflector (x : Fin r → ℝ) : Frame r r :=
  Matrix.of fun i j => (1 : Frame r r) i j - 2 / sq x * x i * x j

private theorem reflect_unit (x : Fin r → ℝ) : (reflector x)ᵀ * reflector x = 1 := by
  by_cases hx : x = 0
  · subst x
    have he : reflector (0 : Fin r → ℝ) = 1 := by ext; simp [reflector]
    simp [he]
  have hn := mt (sq_zero_iff x).mp hx
  ext i j
  let a := 2 / sq x
  have term (k : Fin r) :
      (reflector x)ᵀ i k * reflector x k j =
      (1 : Frame r r) k i * (1 : Frame r r) k j -
      (1 : Frame r r) k i * (a * x k * x j) -
      (1 : Frame r r) k j * (a * x k * x i) +
      a^2 * x i * x j * x k ^ 2 := by
    simp only [reflector,transpose_apply,of_apply,a]
    ring
  rw [Matrix.mul_apply]
  simp_rw [term]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum]
  change _ - _ - _ + a ^ 2 * x i * x j * sq x = _
  simp [Matrix.one_apply,ite_mul]
  dsimp [a]
  simp only [eq_comm (a := j) (b := i)]
  field_simp
  ring

private def score (B Q : Frame r r) : ℝ := ∑ i, ∑ j, B i j * Q i j

private theorem score_reflect (B Q : Frame r r) (x : Fin r → ℝ) :
    score B (Q * reflector x) =
      score B Q - 2 / sq x * ((B *ᵥ x) ⬝ᵥ (Q *ᵥ x)) := by
  have he (i j : Fin r) :
      (Q * reflector x) i j = Q i j - 2 / sq x * x j * (Q *ᵥ x) i := by
    rw [Matrix.mul_apply]
    simp [reflector, mul_sub, sum_sub_distrib, Matrix.one_apply, mul_ite]
    rw [mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun k _ => by ring
  unfold score
  rw [dotProduct,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change _ = _ - 2 / sq x * ((∑ j, B i j * x j) * (Q *ᵥ x) i)
  rw [sum_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [he]; ring

theorem polar_factor (B : Frame r r) :
    ∃ Q ∈ frames r r, ∀ x : Fin r → ℝ, 0 ≤ (B *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
  have hne : (frames r r).Nonempty := ⟨1, by simp [frames]⟩
  have hc : Continuous (score B) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_id.matrix_elem i j)
  obtain ⟨Q,hQ,hmax⟩ := (compact_frames r r).exists_isMaxOn hne hc.continuousOn
  refine ⟨Q,hQ,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hs : 0 < sq x := lt_of_le_of_ne (sq_nonnegative x) (Ne.symm (mt (sq_zero_iff x).mp hx))
  have ho : Q * reflector x ∈ frames r r := by
    change Qᵀ * Q = 1 at hQ
    change _ᵀ * _ = _
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q,hQ,one_mul,reflect_unit]
  have hl := hmax ho
  change score B (Q * reflector x) ≤ score B Q at hl
  rw [score_reflect] at hl
  apply nonneg_of_mul_nonneg_right _ (div_pos (by norm_num : (0:ℝ)<2) hs)
  linarith

/-- Adding a scaled polar factor opens a uniform gap in every input direction. -/
theorem floor_block (B : Frame r r) (d : ℝ) (hd : 0 ≤ d) :
    ∃ Q ∈ frames r r, ∀ x : Fin r → ℝ, d ^ 2 * sq x ≤ sq ((B + d • Q) *ᵥ x) := by
  obtain ⟨Q,ho,hq⟩ := polar_factor B
  refine ⟨Q,ho,fun x => ?_⟩
  have he : sq ((B + d • Q) *ᵥ x) =
      sq (B *ᵥ x) + 2*d*((B *ᵥ x) ⬝ᵥ (Q *ᵥ x)) + d^2*sq (Q *ᵥ x) := by
    simp only [sq_dot, add_mulVec, smul_mulVec,add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul,smul_eq_mul]
    rw [dotProduct_comm (Q *ᵥ x) (B *ᵥ x)]
    ring
  rw [he,isometry_sq ho]
  exact le_add_of_nonneg_left (add_nonneg (sq_nonnegative _)
    (mul_nonneg (mul_nonneg (by norm_num) hd) (hq x)))

end RA18
