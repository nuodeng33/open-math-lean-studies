module

public import RankCompetition.TR05.Cube
public import RankCompetition.TR05.HigherRows

/-!
Single-coordinate changes are exactly affine in every squarefree
Segre chart. Applying the change to a first variation gives the
mixed second variation without a remainder.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open Chart

variable {K Q : Type}

def step (i : K) (a : ℝ) : K → ℝ := Pi.single i a

def axis (i : K) := step i 1

theorem axis_line (s : Finset K) (x : K → ℝ) (i : K) (c : ℝ) :
    m s (x+Pi.single i c) = m s x + Chart.d s x (Pi.single i c) := by
  by_cases hi : i ∈ s
  · rw [Chart.d,sum_eq_single_of_mem i hi]
    · unfold m
      rw [← prod_erase_mul s _ hi,← prod_erase_mul s x hi]
      have he : (∏ u ∈ s.erase i, (x+Pi.single i c : K → ℝ) u) = ∏ u ∈ s.erase i, x u := by
        exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
      rw [he,Pi.add_apply,Pi.single_eq_same];ring
    intro j _ ne; simp [ne]
  have he : ∀ j ∈ s, j ≠ i := fun j hj => ne_of_mem_of_not_mem hj hi
  rw [Chart.d,sum_eq_zero (fun j hj => by simp [he j hj]),add_zero]
  exact prod_congr rfl fun j hj => by simp [he j hj]

theorem change (C : Chart K Q) (x : K → ℝ) (i : K) (c : ℝ) :
    C.val (x+step i c) = C.val x + C.der x (step i c) :=
  funext fun q => axis_line (C.mask q) x i c

theorem move_axis (C : Chart K Q) (x v : K → ℝ) (i : K) (c : ℝ) :
    C.der (x+step i c) v = C.der x v + C.hess x (step i c) v := by
  unfold step
  ext q
  simp only [der_apply,Pi.add_apply,hess]
  rw [Confluence.second_swap]
  simp only [dd,Chart.d,axis_line,mul_add,sum_add_distrib]

theorem diagonal (C : Chart K Q) (i : K) :
    C.hess 0 (axis i) (axis i) = 0 := by
  ext q
  by_cases hi : i ∈ C.mask q
  · rw [hess,dd,sum_eq_single_of_mem i hi]
    · simp only [Chart.d,Pi.zero_apply]
      rw [sum_eq_zero (fun j hj => by simp [axis,step,(mem_erase.mp hj).1]),mul_zero]
    intro j _ he; simp [axis,step,he]
  exact sum_eq_zero (fun j hj => by simp [axis,step,ne_of_mem_of_not_mem hj hi])

def cross (i j : Fin d) : Ambient d := (cube d).hess 0 (axis i) (axis j)

theorem flip (i j : Fin d) : cross i j = cross j i :=
  funext fun _ => Confluence.second_swap _ _ _ _

@[simp] theorem twice (i : Fin d) : cross i i = 0 := diagonal _ _

theorem second (i j : Fin d) (hne : i ≠ j) :
    corner {i,j} = (cube d).val 0 + (cube d).der 0 (axis i) +
      ((cube d).der 0 (axis j) + cross i j) := by
  have he : point {i,j} = (0 : Position d) + step i 1 + step j 1 := by
    ext t
    by_cases h : t=i
    · simp [point,h,hne,step]
    simp [point,h,step,Pi.single_apply]
  rw [corner,he,change,change,move_axis];rfl

end RankCompetition.TR05.Binary
