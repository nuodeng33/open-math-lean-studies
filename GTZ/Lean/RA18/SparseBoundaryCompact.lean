module

public import RA18.SparseBoundaryDrop
public import RA18.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Compactness for a fixed rank after bounding the number of labels.
The auxiliary ball and sphere remain compact at zero row weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {n r : ℕ}

private theorem ball_compact (n : ℕ) : IsCompact {x : Fin n → ℝ | sq x ≤ 1} := by
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset ?_ ?_
  · exact isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  intro x h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hu : x i^2 ≤ 1 := (single_le_sum (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

private theorem sphere_compact (r : ℕ) : IsCompact {x : Fin r → ℝ | sq x = 1} := by
  refine (ball_compact r).of_isClosed_subset ?_ (fun _ h => le_of_eq h)
  exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
    continuous_const

def witness (S : Finset (Fin n)) (p : Frame n r × (Fin n → ℝ)) : Prop :=
  ∃ (x : Fin r → ℝ) (y : Fin n → ℝ), sq x = 1 ∧ sq y ≤ 1 ∧
    ∀ i ∈ S, (p.1 *ᵥ x) i = Real.sqrt (p.2 i) * y i

private theorem witness_closed (S : Finset (Fin n)) (r : ℕ) :
    IsClosed {p : Frame n r × (Fin n → ℝ) | witness S p} := by
  let W := {x : Fin r → ℝ | sq x = 1} ×ˢ {y : Fin n → ℝ | sq y ≤ 1}
  have : CompactSpace ↥W := isCompact_iff_compactSpace.mp
    ((sphere_compact r).prod (ball_compact n))
  let X := Frame n r × (Fin n → ℝ)
  let C := {q : X × ↥W | ∀ i ∈ S, (q.1.1 *ᵥ q.2.val.1) i =
      Real.sqrt (q.1.2 i) * q.2.val.2 i}
  have hc : IsClosed C := by
    unfold C
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ ?_
    · unfold X
      simp only [mulVec,dotProduct]
      exact continuous_finsetSum _ fun j _ =>
        ((continuous_fst.fst.matrix_elem i j).mul
          ((continuous_apply j).comp (continuous_subtypeVal.comp continuous_snd).fst))
    unfold X
    exact (((continuous_apply i).comp continuous_fst.snd).sqrt).mul
      ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd).snd)
  have he : {p : X | witness S p} = Prod.fst '' C := by
    ext p
    constructor
    · rintro ⟨x,y,hx,hy,h⟩
      exact ⟨(p,⟨(x,y),hx,hy⟩),h,rfl⟩
    rintro ⟨⟨p,⟨⟨x,y⟩,hx,hy⟩⟩,h,rfl⟩
    exact ⟨x,y,hx,hy,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hc

def feasible (n r : ℕ) : Set (Frame n r × (Fin n → ℝ)) :=
  (frames n r ×ˢ {w | ∀ i, w i ∈ Set.Icc (0:ℝ) 1}) ∩
    {p | ∀ S, S.card ≤ r → witness S p}

theorem feasible_compact (n r : ℕ) : IsCompact (feasible n r) := by
  have hw : IsCompact {w : Fin n → ℝ | ∀ i, w i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine ((compact_frames n r).prod hw).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun S => isClosed_iInter fun _ => witness_closed S r

def costs (r : ℕ) : Set ℝ :=
  ⋃ n : Fin (r*(r+1)/2+1),
    (fun p : Frame n.val r × (Fin n.val → ℝ) => ∑ i, p.2 i) '' feasible n.val r

theorem costs_compact (r : ℕ) : IsCompact (costs r) := by
  refine isCompact_iUnion fun n => (feasible_compact n.val r).image ?_
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd

end RA18.Weight
