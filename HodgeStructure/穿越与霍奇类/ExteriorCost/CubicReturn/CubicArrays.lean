import CubicEdge

namespace CubicReturn
open Finset

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- At the chosen direction, the root has one scalar entry and its two-site array. -/
structure Root (I J : Type*) where
  a : I → J → ℝ

/-- Leaf tensors after stationarity. The last array uses the joined edge index. -/
structure Leaf (I K L : Type*) where
  a : K → L → ℝ
  b : I → K → ℝ
  c : I → L → ℝ
  d : I → K × L → ℝ

def Root.val (s : Root I J) : Option I → Option J → ℝ
  | none, none => 1
  | some i, some j => s.a i j
  | _, _ => 0

def Leaf.val (s : Leaf I K L) : Option I → Option K → Option L → ℝ
  | none, none, none => 1
  | none, some k, some l => s.a k l
  | some i, some k, none => s.b i k
  | some i, none, some l => s.c i l
  | some i, some k, some l => s.d i (k,l)
  | _, _, _ => 0

def Weight (I J K L : Type*) :=
  Option I → Option J → Option K → Option L → ℝ

structure Signs (I J K L : Type*) where
  w : Weight I J K L
  unit : w none none none none = 1
  small : ∀ i j k l, |w i j k l| ≤ 1

def Leaf.total (s : Leaf I K L) := ∑ i, ∑ k, ∑ l, (s.val i k l)^2

theorem total_slices (s : Leaf I K L) :
    s.total = 1 + mass s.a + mass s.b + mass s.c + mass s.d := by
  simp only [Leaf.total, Fintype.sum_option, Leaf.val, mass, Fintype.sum_prod_type,
    zero_pow (by decide : 2 ≠ 0), sum_const_zero, one_pow, add_zero, zero_add, sum_add_distrib]
  ring

structure LeafNorm (s : Leaf I K L) (v w : ℝ) : Prop where
  a : mass s.a = v^2
  b : mass s.b = v^2
  c : mass s.c = v^2
  d : mass s.d = w^2

theorem total_norm {s : Leaf I K L} {v w : ℝ} (h : LeafNorm s v w) :
    s.total = 1 + 3*v^2 + w^2 := by
  rw [total_slices,h.a,h.b,h.c,h.d]
  ring

def link (r : Root I J) (x : Leaf I K L) (y : Leaf J K L) (s : Signs I J K L) :=
  ∑ i, ∑ j, ∑ k, ∑ l, r.val i j * ((s.w i j k l * x.val i k l) * y.val j k l)

end CubicReturn
