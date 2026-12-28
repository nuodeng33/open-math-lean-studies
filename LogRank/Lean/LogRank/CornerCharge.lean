module

public import LogRank.ExpensiveBranches

/-! Separate Jensen differences along the two axes.
The identity keeps both terms at the opposite endpoints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

def weights (z : ℝ) : Bool → ℝ := fun i => if i then z else 1-z

theorem weights_ok (hz : z ∈ Set.Icc (0:ℝ) 1) : Mass (weights z) := by
  constructor
  · intro i
    cases i <;> simp [weights,hz.1,hz.2,sub_nonneg]
  simp [weights]

theorem weights_avg (z : ℝ) (g : Bool → ℝ) :
    avg (weights z) g = (1-z)*g false + z*g true := by
  simp [avg,weights]
  ring

def ends (x x' : X) (i : Bool) := point (if i then x' else x)

def chord (z : ℝ) (x x' : X) := mix (weights z) (ends x x')

theorem avg_chord (z : ℝ) (x x' : X) (g : X → ℝ) :
    avg (chord z x x') g = (1-z)*g x + z*g x' := by
  rw [chord,avg_of_mix,weights_avg]
  simp [ends,avg_point]

def rowGap (T : Potential X Y) (z : ℝ) (x x' : X) (y : Y) :=
  (1-z)*T (point x) (point y) + z*T (point x') (point y) - T (chord z x x') (point y)

def colGap (T : Potential X Y) (z : ℝ) (x : X) (y y' : Y) :=
  T (point x) (chord z y y') - ((1-z)*T (point x) (point y) + z*T (point x) (point y'))

def bill (T : Potential X Y) (z : ℝ) (x x' : X) (y y' : Y) :=
  (1-z)*(rowGap T z x x' y + colGap T z x y y') +
  z*(rowGap T z x x' y' + colGap T z x' y y')

omit [Fintype X] [Fintype Y] in
theorem bill_identity (T : Potential X Y) (z : ℝ) (x x' : X) (y y' : Y) :
    avg (weights z) (fun i => T (ends x x' i) (mix (weights z) (ends y y'))) -
    avg (weights z) (fun i => T (mix (weights z) (ends x x')) (ends y y' i)) =
    bill T z x x' y y' := by
  rw [weights_avg,weights_avg]
  change (1-z)*T (point x) (chord z y y') + z*T (point x') (chord z y y') -
    ((1-z)*T (chord z x x') (point y) + z*T (chord z x x') (point y')) = _
  unfold bill rowGap colGap
  ring

theorem mass_ends (x x' : X) (i) : Mass (ends x x' i) := point_mass _

theorem deficit (F : Matrix X Y ℝ) (z : ℝ) (x x' : X) (y y' : Y) :
    pair F (mix (weights z) (ends x x')) (mix (weights z) (ends y y')) -
      avg (weights z) (fun i => pair F (ends x x' i) (ends y y' i)) =
    z*(1-z)*(F x y' + F x' y - F x y - F x' y') := by
  simp only [mix_left,mix_right,weights_avg,ends,pair_point,Bool.false_eq_true,↓reduceIte]
  ring

def Pays (F : Matrix X Y ℝ) (z : ℝ) (T : Potential X Y) : Prop :=
  ∀ x x' y y', z*(1-z)*(F x y' + F x' y - F x y - F x' y') ≤ bill T z x x' y y'

theorem by_relative (ht : Relative F n T) (hz : z ∈ Set.Icc (0:ℝ) 1) : Pays F z T := by
  intro x x' y y'
  rw [← deficit,← bill_identity]
  exact (le_max_left _ _).trans (ht.pay (weights z) _ _ (weights_ok hz)
    (mass_ends _ _) (mass_ends _ _))

theorem by_controls {c : ℝ} (ht : Controls F c T) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Pays F z T := by
  intro x x' y y'
  rw [← deficit,← bill_identity]
  exact (neg_le_abs _ |>.trans' (by rw [neg_sub])).trans (ht.pay (weights z) _ _ (weights_ok hz)
    (mass_ends _ _) (mass_ends _ _))

end LogRank.Corners
