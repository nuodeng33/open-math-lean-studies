module

public import RA18.Polar
public import StructureCompetition.FiniteCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A row strategy repairs an input by a perturbation in the ambient
Euclidean operator norm. Targets are isometries, and repaired blocks are
required to have a singular value floor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RA18
open Matrix Finset StructureCompetition
open scoped Matrix.Norms.L2Operator
variable {n r : ℕ}

def embed (I : Choice n r) : Frame n r :=
  Matrix.of fun i k => if i = (order I k).val then 1 else 0

theorem embed_frame (I : Choice n r) : embed I ∈ frames n r := by
  change (embed I)ᵀ * embed I = 1
  ext j k
  simp [embed,Matrix.mul_apply,Matrix.one_apply,Function.swap,eq_comm]

theorem block_embed (I : Choice n r) (Q : Frame r r) : block (embed I * Q) I = Q := by
  ext j k
  simp [block,embed,Matrix.mul_apply,ite_mul]

theorem embed_isometry (I : Choice n r) (Q : Frame r r) (hQ : Q ∈ frames r r) :
    embed I * Q ∈ frames n r := by
  have hh : (embed I)ᵀ * embed I = 1 := embed_frame I
  change (embed I * Q)ᵀ * (embed I * Q) = 1
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (embed I)ᵀ,hh,one_mul]
  exact hQ

/-- The attainable matrices for row set I at threshold d. -/
def accept (d : ℝ) (I : Choice n r) : Set (Frame n r) :=
  {A | ∀ x, d^2 * sq x ≤ sq (block A I *ᵥ x)}

theorem accept_closed (d : ℝ) (I : Choice n r) : IsClosed (accept d I) := by
  have he : accept d I = ⋂ x, {A | d^2 * sq x ≤ sq (block A I *ᵥ x)} := by
    ext A
    simp [accept]
  rw [he]
  refine isClosed_iInter fun x => isClosed_le continuous_const ?_
  have hb : Continuous fun A : Frame n r => block A I :=
    continuous_matrix fun i j => continuous_id.matrix_elem (order I i).val j
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (hb.matrix_mulVec continuous_const)).pow 2

theorem close_accept (d : ℝ) (I : Choice n r) :
    closedAttainable (accept d) I = accept d I := (accept_closed d I).closure_eq

theorem repair (d : ℝ) (hd : 0 ≤ d) (I : Choice n r) (A : Frame n r) :
    ∃ B ∈ accept d I, dist A B ≤ d := by
  obtain ⟨Q,hQ,hq⟩ := floor_block (block A I) d hd
  refine ⟨A + d • (embed I * Q),?_,?_⟩
  · have h : block (A + d • (embed I * Q)) I = block A I + d • Q := by
      change block A I + d • block (embed I * Q) I = _
      rw [block_embed]
    intro x
    rw [h]
    exact hq x
  · rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd (unit_bound (embed_isometry I Q hQ))

theorem accept_nonempty (d : ℝ) (hd : 0 ≤ d) (I : Choice n r) : (accept d I).Nonempty := by
  obtain ⟨A,h,-⟩ := repair d hd I 0
  exact ⟨A,h⟩

theorem cost_le (d : ℝ) (hd : 0 ≤ d) (I : Choice n r) (A : Frame n r) :
    strategyErr (accept d) I A ≤ d := by
  obtain ⟨B,hB,h⟩ := repair d hd I A
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem hB).trans h

theorem private_column (I J : Choice n r) (hne : I ≠ J) :
    ∃ k : Fin r, (order I k).val ∉ J.val := by
  by_contra! h
  apply hne
  apply Subtype.ext
  refine eq_of_subset_of_card_le ?_ (by rw [I.property,J.property])
  intro i hi
  obtain ⟨k,hk⟩ := (order I).surjective ⟨i,hi⟩
  simpa only [hk] using h k

theorem distance_to_other (d : ℝ) (hd : 0 ≤ d) (I J : Choice n r) (hne : I ≠ J)
    (B : Frame n r) (hB : B ∈ accept d J) : d ≤ dist (embed I) B := by
  obtain ⟨k,hk⟩ := private_column I J hne
  let v : Fin r → ℝ := Pi.single k 1
  have hv : sq v = 1 := by simp [v,sq,Pi.single_apply,ite_pow]
  have hi : sq (block B J *ᵥ v) ≤ sq ((B - embed I) *ᵥ v) := by
    calc
      _ = ∑ i ∈ J.val, ((B - embed I) *ᵥ v) i ^ 2 := by
        rw [block_sq]
        refine sum_congr rfl fun i h => ?_
        have hne' : i ≠ (order I k).val := fun eq => hk (eq ▸ h)
        simp [v,Matrix.col,embed,Function.swap,hne']
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hh := (hB v).trans hi
  rw [hv,mul_one] at hh
  have hn := (B - embed I).l2_opNorm_mulVec v
  rw [norm_coord,norm_coord,hv,Real.sqrt_one,mul_one] at hn
  rw [dist_comm,dist_eq_norm]
  exact (Real.sqrt_sq hd) ▸ (Real.sqrt_le_sqrt hh).trans hn

theorem full_cost_other (d : ℝ) (hd : 0 ≤ d) (I J : Choice n r) (hne : I ≠ J) :
    strategyErr (accept d) J (embed I) = d := by
  refine le_antisymm (cost_le d hd _ _) ?_
  rw [strategyErr_eq_infDist_S,Metric.le_infDist (accept_nonempty d hd J)]
  exact fun B hB => distance_to_other d hd I J hne B hB

end RA18
