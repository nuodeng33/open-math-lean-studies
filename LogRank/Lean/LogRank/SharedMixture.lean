module

public import LogRank.RobustBarrier

/-! Mixtures of any finite size get the same relative price
as their constituents. The randomness is shared. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open PolygonXC
variable {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

variable {P : I → X → ℝ} {Q : I → Y → ℝ} {T : Potential X Y}
open Paths
variable {B : J → Matrix X Y ℝ} {W : J → ℝ} {D : J → Potential X Y}

theorem avg_tangent {c : ℝ} (hw : Mass w) (hs : ∀ i, 0 ≤ s i) :
    avg w (fun i => 2*s i*(c-log (s i))) ≤ 2*avg w s*(c-log (avg w s)) := by
  rcases (avg_nn hw hs).eq_or_lt with he|he
  · rw [avg_void hw hs he.symm _ (by intro i h; simp only [h]; ring),← he]
    simp
  have h (i) : 2*s i*(c-log (s i)) ≤ 2*((c-log (avg w s)-1)*s i + avg w s) := by
    linarith only [Signal.portion (hs i) he]
  have hh := avg_mono hw h
  rw [avg_scale,avg_plus,avg_scale,avg_const hw] at hh
  exact hh.trans_eq (by ring)

theorem avg_positive (hw : Mass w) (s : I → ℝ) :
    max (avg w s) 0 ≤ avg w (fun i => max (s i) 0) :=
  max_le (avg_mono hw fun _ => le_max_left _ _) (avg_nn hw fun _ => le_max_right _ _)

theorem abs_avg (hw : Mass w) (s : I → ℝ) :
    |avg w s| ≤ avg w fun i => |s i| := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro i _
  rw [abs_mul,abs_of_nonneg (hw.1 i)]

def lottery (W : J → ℝ) (B : J → Matrix X Y ℝ) : Matrix X Y ℝ :=
  Matrix.of fun x y => avg W (fun j => B j x y)

def blended (W : J → ℝ) (D : J → Potential X Y) : Potential X Y :=
  fun p q => avg W (fun j => D j p q)

theorem blend_mean (W : J → ℝ) (B : J → Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) :
    pair (lottery W B) p q = avg W fun j => pair (B j) p q := by
  have hh (x) : avg q (lottery W B x) = avg W fun j => avg q (B j x) :=
    avg_swap q W fun y j => B j x y
  simp only [pair,hh]
  exact avg_swap _ _ _

theorem blend_pay (hw : Mass W) (ht : ∀ j, Relative (B j) n (D j))
    (hi : Mass w) (hp : ∀ i, Mass (P i)) (hq : ∀ i, Mass (Q i)) :
    reduction (lottery W B) w P Q ≤ avg w (fun i => blended W D (P i) (mix w Q)) -
    avg w (fun i => blended W D (mix w P) (Q i)) := by
  have hh := (avg_positive hw (fun j => pair (B j) (mix w P) (mix w Q) -
    avg w (fun i => pair (B j) (P i) (Q i)))).trans
    (avg_mono hw fun j => (ht j).pay w P Q hi hp hq)
  rw [avg_minus,avg_minus] at hh
  simp only [reduction,blend_mean,blended]
  rw [avg_swap w W,avg_swap w W,avg_swap w W]
  exact hh

theorem blend_relative (hw : Mass W) (hf : ∀ j x y, 0 ≤ B j x y)
    (ht : ∀ j, Relative (B j) n (D j)) :
    Relative (lottery W B) n (blended W D) := by
  refine ⟨fun p q hp hq => ?_,fun {_} _ _ _ _ => blend_pay hw ht⟩
  rw [blend_mean]
  exact ((abs_avg hw _).trans (avg_mono hw fun j => (ht j).bound _ _ hp hq)).trans
    (avg_tangent hw fun j => avg_nn hp fun x => avg_nn hq (hf j x))

end LogRank.Saddle
