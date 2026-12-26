module

public import TR03.CofStep
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Sq ι} {C : Finset ι} {r : ℕ}
  {i : ι}

open scoped Matrix.Norms.L2Operator

theorem minor_exists (h : Projection P) {r : ℕ} (ht : (r : ℝ) ≤ P.trace) :
    ∃ I : Finset ι, I.card = r ∧ minor P I ≠ 0 := by
  induction r with
  | zero =>
    exact ⟨∅,rfl,by simp [minor,principal]⟩
  | succ r ih =>
    rw [Nat.cast_succ] at ht
    obtain ⟨S,hs,hS⟩ := ih (by linarith)
    have he : 0 < (residual P S).trace := by rw [residual_trace h hS,hs]; linarith
    obtain ⟨i,hi⟩ : ∃ i, 0 < residual P S i i := by
      by_contra! hx
      exact he.not_ge (sum_nonpos fun i _ => hx i)
    have hn : i ∉ S := fun hh => hi.ne' (vanishes h hS hh _)
    refine ⟨insert i S,by rw [card_insert_of_notMem hn,hs],?_⟩
    rw [minor_one hS ⟨i,mem_compl.mpr hn⟩]
    exact mul_ne_zero hS hi.ne'

theorem mass_positive (h : Projection P) (ht : P.trace = (r : ℝ)) : 0 < layer r P := by
  obtain ⟨I,hi,hh⟩ := minor_exists h ht.ge
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨I,mem_powersetCard.mpr ⟨subset_univ _,hi⟩,sq_pos_of_ne_zero hh⟩

theorem proj_norm (h : Projection P) : ‖P‖ ≤ 1 := by
  have he := CStarRing.norm_star_mul_self (x := P)
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,h.symm,h.idem] at he
  nlinarith

def allP (ι : Type) [Fintype ι] (r : ℕ) : Set (Sq ι) :=
  {A | Projection A ∧ A.trace = (r:ℝ)}

def ball (ι : Type) [Fintype ι] : Set (ι → ℝ) := {v | normSq v ≤ 1}

theorem compact_proj (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    IsCompact (allP ι r) := by
  refine (isCompact_closedBall (0 : Sq ι) 1).of_isClosed_subset ?_ ?_
  · have he : allP ι r = ({A : Sq ι | Aᵀ = A} ∩ {A | A*A = A}) ∩
        {A | A.trace = (r:ℝ)} := by
      ext x
      exact ⟨fun h => ⟨⟨h.1.symm,h.1.idem⟩,h.2⟩,
        fun h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩⟩
    rw [he]
    exact ((isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id)).inter
        (isClosed_eq continuous_id.matrix_trace continuous_const)
  intro A h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact proj_norm h.1

theorem compact_ball (ι : Type) [Fintype ι] : IsCompact (ball ι) := by
  refine (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset ?_ ?_
  · exact isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  intro v h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hu : v i^2 ≤ 1 := (single_le_sum (f := fun j => v j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem mass_cont (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Continuous (layer (ι := ι) r) :=
  continuous_finsetSum _ fun I _ =>
    ((continuous_id.matrix_submatrix (Subtype.val : I → ι) Subtype.val).matrix_det).pow 2

theorem total_cont (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Continuous fun p : Sq ι × (ι → ℝ) => total r p.1 p.2 := by
  refine continuous_finsetSum _ fun S _ => Continuous.pow
    (continuous_finsetSum _ fun i _ => ?_) 2
  refine ((continuous_apply i).comp continuous_snd).mul ?_
  unfold col
  split
  · exact continuous_const
  exact (continuous_fst.matrix_submatrix
    (Subtype.val : ↥(insert i S) → ι) Subtype.val).matrix_det

end TR03.Cof
