import OnlyOrbitUnique
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic

namespace OnlyOrbit

structure Label (s : Case) where
  i : ℕ
  j : ℕ
  hi : i < p s
  hj : 0 < j
  gj : j < p s

def selected {s : Case} (x : Label s) := x.i = 1 ∧ x.j = p s-1

variable {s : Case} {F : Type*} [Field F] {ι G : Type*}

def compatible (l : ι → Label s) (rowMap : ι → F) :=
    ∀ t : ι, ∀ k ∈ units s, row s (l t).i (l t).j k ≠ row s 1 (p s-1) k → rowMap t = 0

def passive (l : ι → Label s) (signal : ι → F) :=
   ∀ t, selected (l t) → signal t = 0

def read (support : List ι) (rowMap signal : ι → F) :=
    (support.map (fun t => rowMap t * signal t)).sum

theorem blocked {l : ι → Label s} {rowMap signal : ι → F}
    (h : compatible l rowMap) (k : passive l signal) (support : List ι) :
    read support rowMap signal = 0 := by
  induction support with
  | nil => rfl
  | cons t ts ih =>
    have z : rowMap t * signal t = 0 := by
      by_cases w : rowMap t = 0
      · rw [w,zero_mul]
      · have j := mark (l t).hi (l t).hj (l t).gj (rowMap t) w (h t)
        rw [k t j,mul_zero]
    unfold read at ih ⊢
    simp only [List.map_cons,List.sum_cons,z,ih,zero_add]

def residue (l : ι → Label s) (signal : ι → F) (angle : G → F) :=
  ∀ t, selected (l t) → ∀ g, angle g * signal t = signal t

theorem detected {l : ι → Label s} {rowMap signal : ι → F} {angle : G → F}
    {support : List ι} (h : compatible l rowMap) (hx : residue l signal angle)
    (test : read support rowMap signal ≠ 0) : ∀ g, angle g = 1 := by
  intro g
  by_contra ne
  apply test
  apply blocked h
  intro t ht
  have f := hx t ht g
  have p : (angle g-1)*signal t = 0 := by rw [sub_mul,f,one_mul,sub_self]
  exact (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr ne)

end OnlyOrbit
