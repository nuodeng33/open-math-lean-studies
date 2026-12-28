module

public import SignCompetition.Inverse
public import SignCompetition.Chamber
public import SignCompetition.Fold
public import StructureCompetition.StableCore.CoreEquivalence

/-!
Two connected families of actual 54-slot programs. At each selected
program a local right inverse through that program works on the
closure of the **entire** image. This is what certifies the stable
core, rather than just path connectedness in the parameter space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget Filter Topology StructureCompetition

namespace SignCompetition.Four
open Coordinates

def side (s : Bool) : Set ℝ := if s then Ioi 0 else Iio 0

theorem side_ne {s : Bool} {l : ℝ} (hl : l ∈ side s) : l ≠ 0 := by
  cases s <;> simp [side] at hl <;> first | exact ne_of_lt hl | exact ne_of_gt hl

theorem side_open (s : Bool) : IsOpen (side s) := by
  unfold side
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

theorem side_connected (s : Bool) : IsPathConnected (side s) := by
  apply (side_open s).isConnected_iff_isPathConnected.mp
  unfold side
  split
  · exact isConnected_Ioi
  · exact isConnected_Iio

abbrev Frame := ℝ × (ℝ × Top × Low) × ℝ × ℝ × ℝ × ℝ

def frame (t : Frame) : Params 4 :=
  seed t.1 t.2.1.1 t.2.1.2.1 t.2.1.2.2 t.2.2.2.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

theorem continuous_frame : Continuous frame := by
  unfold frame
  apply continuous_seed <;> fun_prop

def region (s : Bool) : Set Frame := side s ×ˢ univ ×ˢ Ioi 0 ×ˢ chamber

theorem open_region (s : Bool) : IsOpen (region s) :=
  (side_open s).prod (isOpen_univ.prod (isOpen_Ioi.prod chamber_open))

def patch (s : Bool) := frame '' region s

theorem path_patch (s : Bool) : IsPathConnected (patch s) := by
  have hp : IsPathConnected (Ioi (0 : ℝ)) := isOpen_Ioi.isConnected_iff_isPathConnected.mp
    isConnected_Ioi
  exact ((side_connected s).prod (isPathConnected_univ.prod
    (hp.prod chamber_pathConnected))).image continuous_frame

variable {b : ℝ}

def recover (hb : b < 1) (u : Trace b) (y : ℝ) : Frame :=
  let c := data hb u
  (lead hb u, (shift hb u, topOf c, lowOf c), √y, alpha c,
    -V c / (2 * √y), -Coordinates.W c / (2 * √y))

theorem recover_cont {hb : b < 1} {u : Trace b} (hl : lead hb u ≠ 0)
    {Y : Trace b → ℝ} (hc : ContinuousAt Y u) (hy : 0 < Y u) :
    ContinuousAt (fun v => recover hb v (Y v)) u := by
  have ha := shift_cont hl
  have hv := data_cont hl
  have ht := (lead_cont hb).continuousAt (x := u)
  have hne : (2 : ℝ) * √(Y u) ≠ 0 := by positivity
  unfold recover
  fun_prop (disch := exact hne)

theorem recover_eq {hb : b < 1} {u : Trace b}
    (hu : u ∈ closure (range (output 4 b))) (hl : lead hb u ≠ 0)
    {y : ℝ} (hy : 0 < y)
    (he : Z (data hb u) = alpha (data hb u) * y -
      V (data hb u) * Coordinates.W (data hb u) / (2*y)) :
    output 4 b (frame (recover hb u y)) = u := by
  let c := data hb u
  let F := -V c / (2 * √y)
  let G := -Coordinates.W c / (2 * √y)
  have h₁ : -2 * √y * F = V c := by unfold F; field_simp
  have h₂ : -2 * √y * G = Coordinates.W c := by unfold G; field_simp
  have h₃ : alpha c * (√y)^2 - 2*F*G = Z c := by
    rw [Real.sq_sqrt hy.le]
    change Z c = alpha c * y - V c * Coordinates.W c / (2*y) at he
    rw [he]
    unfold F G
    field_simp
    ring_nf
    rw [Real.sq_sqrt hy.le]
    ring
  have heval (x : ℝ) : (program 4 (frame (recover hb u y))).eval x =
      reconstructed hb u x := by
    change (program 4 (seed (lead hb u) (shift hb u) (topOf c) (lowOf c)
      (alpha c) (√y) F G)).eval x = _
    rw [seed_eval, model, h₁, h₂, h₃]
    rfl
  apply ContinuousMap.ext
  intro x
  rw [(closure_values hu hl).exact_on x]
  exact Prod.ext (heval _) (heval _)

end SignCompetition.Four
