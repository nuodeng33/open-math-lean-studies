module

public import LogRank.BandsPolar

/-! Realizing the cubic blocks on a common Boolean cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


def cube (s : Finset V) (x : V) : ℝ := if x ∈ s then 1 else 0

omit [Fintype V] in
theorem zero_cube : cube (∅ : Finset V) = 0 := by
  funext x
  simp [cube]

omit [Fintype V] in
theorem add_cube {x : V} {s : Finset V} (hx : x ∉ s) :
    cube (insert x s) = e x + cube s := by
  funext y
  by_cases h : y = x
  · subst y
    simp [cube,e,hx]
  simp [cube,e,h]

omit [Fintype V] in
theorem cube_space (s : Finset V) :
    Jet.eval (cube s) ∈ space (d := 3) cube ∅ := by
  simpa only [zero_cube,sub_zero] using eval_mem (d := 3) cube ∅ s

omit [Fintype V] in
theorem triple_space {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triple x y z ∈ space cube ∅ := by
  have one (u : V) : cube {u} = e u := by
    funext t
    simp [cube,e]
  have two {u v : V} (hu : u ≠ v) : cube {u,v} = e u + e v := by
    rw [add_cube (by simpa using hu),one]
  have three : cube {x,y,z} = e x + e y + e z := by
    rw [add_cube (by simp [hxy,hxz]),two hyz,add_assoc]
  rw [polar,← three,← two hxy,← two hxz,← two hyz,← one x,← one y,← one z,← zero_cube]
  repeat' first | exact cube_space _ | apply Submodule.sub_mem | apply Submodule.add_mem

end LogRank.Bands
