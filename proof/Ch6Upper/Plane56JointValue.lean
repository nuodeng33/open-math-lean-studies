module
public import Hist56.PhysicalChain
public import Ch6Upper.Plane56Cone

@[expose] public section

/-! Worst errors using all circuit outputs before closure. The maximum
over the reduced base is taken in the 51 original coordinates. -/
namespace Ch6Upper.Plane56.ThinError
open Set Metric Polynomial MultiplicationBudget.DropUnion
open StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection
open MF25.ChapterSix.RealHistory MF25.ChapterSix.UpperComplete MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000

def jointValue : ℝ := sSup ((fun y => min (eH56 y) (eL56 y)) '' unitBox56)

theorem joint_max :
    IsGreatest ((fun y => min (eH56 y) (eL56 y)) '' unitBox56) jointValue := by
  obtain ⟨_,_,hm⟩ := actual_J56_attained
  rw [jointValue,hm.csSup_eq]
  exact hm

theorem at_base (x : Base) (hx : x ∈ unitBox56) :
    min (eH56 x) (eL56 x) ≤ jointValue := joint_max.2 ⟨x,hx,rfl⟩

theorem joint_bounds (x : Base) (hx : x ∈ unitBox56) (a : ℝ) :
    infDist (pair x a) jointBoundary56 ≤ jointValue := by
  have hb : BddAbove (range fun t : ℝ => infDist (pair x t) jointBoundary56) := by
    refine ⟨dist x zeroHigh,?_⟩
    rintro _ ⟨t,rfl⟩
    rw [←dist_same_height x zeroHigh t]
    exact infDist_le_dist_of_mem (subset_closure (s:=rawHorizontal ∪ rawTilted)
      (Or.inr (tilted_anchor t)))
  refine (le_ciSup hb a).trans ?_
  rw [normalized_degree56_error]
  exact at_base x hx

theorem joint_nonneg : 0 ≤ jointValue := by
  have h : (0:Base) ∈ unitBox56 := by
    rw [mem_unitBox56]
    intro i
    change (-1:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
    norm_num
  exact infDist_nonneg.trans (joint_bounds 0 h 0)

def sevenSet : Set (VectorAt 44) :=
  {x | (make x).coeff 44 ≠ 0 ∧ Output initial 7 (make x)}
def sevenError := peak (completed sevenSet)

theorem seven_stable : stable sevenSet := by
  rintro a x ha ⟨hn,V,hg,hp⟩
  refine ⟨?_,V,hg,?_⟩
  · rw [make_scale,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    exact mul_ne_zero ha.ne' hn
  · rw [make_scale]
    exact V.smul_mem a hp

theorem seven_nonempty : sevenSet.Nonempty := by
  let Xr := (X : ℝ[X])
  have h0 : Program initial 0 initial := .start
  have x1 : Xr^1 ∈ initial := by rw [pow_one]; exact initial_X
  let V1 := augment initial (Xr^1 * Xr^1)
  have h1 : Program initial 1 V1 := h0.gate x1 x1
  have x2 : Xr^2 ∈ V1 := by
    rw [show (2:ℕ) = 1+1 by decide,pow_add]
    exact new_mem _ _
  let V2 := augment V1 (Xr^2 * Xr^2)
  have h2 : Program initial 2 V2 := h1.gate x2 x2
  have x4 : Xr^4 ∈ V2 := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact new_mem _ _
  let V3 := augment V2 (Xr^4 * Xr^4)
  have h3 : Program initial 3 V3 := h2.gate x4 x4
  have x8 : Xr^8 ∈ V3 := by
    rw [show (8:ℕ) = 4+4 by decide,pow_add]
    exact new_mem _ _
  let V4 := augment V3 (Xr^8 * Xr^8)
  have h4 : Program initial 4 V4 := h3.gate x8 x8
  have x16 : Xr^16 ∈ V4 := by
    rw [show (16:ℕ) = 8+8 by decide,pow_add]
    exact new_mem _ _
  let V5 := augment V4 (Xr^16 * Xr^16)
  have h5 : Program initial 5 V5 := h4.gate x16 x16
  have x32 : Xr^32 ∈ V5 := by
    rw [show (32:ℕ) = 16+16 by decide,pow_add]
    exact new_mem _ _
  let V6 := augment V5 (Xr^32 * Xr^8)
  have h6 : Program initial 6 V6 := h5.gate x32 (old_mem (old_mem x8))
  have x40 : Xr^40 ∈ V6 := by
    rw [show (40:ℕ) = 32+8 by decide,pow_add]
    exact new_mem _ _
  let V7 := augment V6 (Xr^40 * Xr^4)
  have h7 : Program initial 7 V7 := h6.gate x40 (old_mem (old_mem (old_mem (old_mem x4))))
  have x44 : Xr^44 ∈ V7 := by
    rw [show (44:ℕ) = 40+4 by decide,pow_add]
    exact new_mem _ _
  have dk : (Xr^44).natDegree < 45 := by simp [Xr]
  refine ⟨(fun i : Fin 45 => (Xr^44).coeff i.val),?_⟩
  unfold sevenSet
  simp only [Set.mem_ofPred_eq]
  have eq : make (fun i : Fin 45 => (Xr^44).coeff i.val) = Xr^44 := make_inv dk
  rw [eq]
  exact ⟨by simp [Xr,coeff_X_pow],V7,h7,x44⟩

theorem at_most_one {d : ℕ} {S : Set (VectorAt d)}
    (ne : S.Nonempty) (hs : stable S) : peak (completed S) ≤ 1 := by
  obtain ⟨x,hx,he,_⟩ := peak_attained (completed S)
  rw [←he]
  exact (infDist_le_dist_of_mem (origin ne hs)).trans (by rw [dist_zero_right,hx])

theorem seven_range : 0 ≤ sevenError ∧ sevenError ≤ 1 :=
  ⟨peak_nonneg _,at_most_one seven_nonempty seven_stable⟩

theorem eight_range : 0 ≤ allError ∧ allError ≤ 1 :=
  ⟨peak_nonneg _,at_most_one (listed_nonempty.mono listed32_subset_full) full_stable⟩

#print axioms joint_max
#print axioms joint_bounds
#print axioms seven_nonempty
#print axioms seven_range
#print axioms eight_range
end
end Ch6Upper.Plane56.ThinError
