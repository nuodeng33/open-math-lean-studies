module

public import LogRank.AllCornerTests

/-! A single function covers both color tests on the same
interval. Only the bit matrix sets the scale. -/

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

variable {p₀ : X → ℝ} {q₀ : Y → ℝ} {c : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem complement (f : X → Y → Bool) (b : Bool) (hp : Mass p₀) (hq : Mass q₀) :
    pair (colorMatrix f (!b)) p₀ q₀ = 1-pair (colorMatrix f b) p₀ q₀ := by
  have hh (x) : colorMatrix f (!b) x = fun y => 1-colorMatrix f b x y := by
    ext y
    cases hv : f x y <;> cases b <;> simp [hv]
  simp only [pair,hh,avg_minus,avg_const hq,avg_const hp]

omit [DecidableEq X] [DecidableEq Y] in
theorem other (hc : Controls (bitMatrix f) c T) (b : Bool) :
    Controls (colorMatrix f b) c T := by
  cases b
  · refine ⟨hc.bound,?_⟩
    intro I _ w P Q hw hp hq
    have hh := hc.pay w P Q hw hp hq
    have he i := complement f true (hp i) (hq i)
    have hv := complement f true (mass_mix hw hp) (mass_mix hw hq)
    simp only [Bool.not_true,colorMatrix_true] at he hv
    rw [rewardAt,hv]
    simp only [he,avg_minus,avg_const hw]
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hh
  exact hc

structure Ready (f : X → Y → Bool) (T : Potential X Y) (c : ℝ) : Prop where
  all : Controls (bitMatrix f) c T
  test : ∀ b z, 0 < z → z ≤ step (bitMatrix f).rank → Test f b z T

theorem ready (f : X → Y → Bool) :
    ∃ T, Ready f T (64*scale (bitMatrix f).rank) ∧ Invariant (bitMatrix f) T := by
  have hf (x y) : |bitMatrix f x y| ≤ 1 := by cases hv : f x y <;> simp [hv]
  obtain ⟨a,v,ha,hv,he⟩ := factor hf
  have hu (y) : v y ∈ polar a := ⟨hv y,fun x => (he x y).symm ▸ hf x y⟩
  have hc := inside_controls ha hu he
  refine ⟨inside a v,⟨hc,fun b z hz hs => ?_⟩,inside_invariant he⟩
  have hh := hs.trans (step_range _).2
  have ht : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.le,by linarith⟩
  exact ⟨hz,by linarith,by_controls (other hc b) ht,
    fun x x' y _ _ => (row_inside ha hu ht x x' y).trans (endpoint_bound hs),
    fun x y y' _ _ => (col_inside ha hu ht x y y').trans (endpoint_bound hs)⟩

end LogRank.Corners
