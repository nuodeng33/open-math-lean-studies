module

public import LogRank.RawPacking

/-! Replacing the values off pairs of laws preserves all
tests. The invariant extension used below is defined explicitly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable {S : Potential X Y}

def OnLaws (T S : Potential X Y) : Prop :=
  ∀ p q, Mass p → Mass q → T p q = S p q

omit [DecidableEq X] [DecidableEq Y] in
theorem OnLaws.controls (he : OnLaws T S) {c : ℝ} (ht : Controls F c T) :
    Controls F c S := by
  refine ⟨fun p q hp hq => by rw [← he _ _ hp hq];exact ht.bound _ _ hp hq,?_⟩
  intro I _ w P Q hw hp hq
  simp only [← fun i => he _ _ (hp i) (mass_mix hw hq),← fun i => he _ _ (mass_mix hw hp) (hq i)]
  exact ht.pay w P Q hw hp hq

theorem OnLaws.row_eq (he : OnLaws T S) (hz : z ∈ Set.Icc (0:ℝ) 1) (x x' y) :
    rowGap T z x x' y = rowGap S z x x' y := by
  have h : Mass (chord z x x') := mass_mix (weights_ok hz) (mass_ends x x')
  rw [rowGap,rowGap,he _ _ (point_mass x) (point_mass y),he _ _ (point_mass x') (point_mass y),
    he _ _ h (point_mass y)]

theorem OnLaws.col_eq (he : OnLaws T S) (hz : z ∈ Set.Icc (0:ℝ) 1) (x y y') :
    colGap T z x y y' = colGap S z x y y' := by
  have h : Mass (chord z y y') := mass_mix (weights_ok hz) (mass_ends y y')
  rw [colGap,colGap,he _ _ (point_mass x) (point_mass y),he _ _ (point_mass x) (point_mass y'),
    he _ _ (point_mass x) h]

theorem OnLaws.ready (he : OnLaws T S) {c : ℝ} (ht : Ready f T c) : Ready f S c := by
  have hc := he.controls ht.all
  refine ⟨hc,fun b z hz hs => ?_⟩
  have hv := ht.test b z hz hs
  have hu : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.le,by linarith [hv.small]⟩
  refine ⟨hv.pos,hv.small,by_controls (other hc b) hu,?_,?_⟩
  · intro x x' y ha hb
    rw [← he.row_eq hu]
    exact hv.rows _ _ _ ha hb
  intro x y y' ha hb
  rw [← he.col_eq hu]
  exact hv.cols _ _ _ ha hb

theorem OnLaws.sparse (he : OnLaws T S) (ht : Sparse f b T z k)
    (hz : z ∈ Set.Icc (0:ℝ) 1) : Sparse f b S z k := by
  constructor
  · simp only [← he.row_eq hz]
    exact ht.rows
  simp only [← he.col_eq hz]
  exact ht.cols

end LogRank.Corners
