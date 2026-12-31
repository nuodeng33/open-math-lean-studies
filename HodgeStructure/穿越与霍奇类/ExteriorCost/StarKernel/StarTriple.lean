import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

namespace StarKernel

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] V →ₗ[ℚ] ℚ

structure Triple (q : Form V) (b a c d : V) : Prop where
  symm : ∀ x y, q x y = q y x
  bb : q b b = -2
  aa : q a a = -2
  cc : q c c = -2
  dd : q d d = -2
  ba : q b a = 1
  bc : q b c = 1
  bd : q b d = 1
  ac : q a c = 0
  ad : q a d = 0
  cd : q c d = 0

def reflect (q : Form V) (a x : V) : V := x + q a x • a

def cox (q : Form V) (b a c d x : V) : V :=
  reflect q b (reflect q a (reflect q c (reflect q d x)))

def three (q : Form V) (b a c d x : V) : V :=
  cox q b a c d (cox q b a c d (cox q b a c d x))

def leaves (q : Form V) (a c d x : V) : V :=
  q a x • a + q c x • c + q d x • d

def value (q : Form V) (b a c d x : V) : ℚ :=
  q b x + q a x + q c x + q d x

variable {q : Form V} {b a c d : V}

theorem one_step (h : Triple q b a c d) (x : V) :
    cox q b a c d x = x + leaves q a c d x + value q b a c d x • b := by
  simp only [cox, reflect, map_add, map_smul, smul_eq_mul, h.ba, h.bc,h.bd,
             h.cd, h.ac,h.ad, leaves,value]
  module

theorem read_step (h : Triple q b a c d) (x : V) :
    q b (cox q b a c d x) = -value q b a c d x ∧
    q a (cox q b a c d x) = value q b a c d x - q a x ∧
    q c (cox q b a c d x) = value q b a c d x - q c x ∧
    q d (cox q b a c d x) = value q b a c d x - q d x := by
  rw [one_step h]
  simp only [leaves, value, map_add, map_smul, smul_eq_mul,
             h.symm a b,h.symm c b,h.symm d b,h.symm c a,h.symm d a,h.symm d c,
             h.bb,h.ba,h.bc,h.bd,h.aa,h.cc,h.dd,h.ac,h.ad,h.cd]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem second (h : Triple q b a c d) (x : V) :
    leaves q a c d (cox q b a c d x) =
      value q b a c d x • (a+c+d) - leaves q a c d x ∧
    value q b a c d (cox q b a c d x) = value q b a c d x + q b x := by
  obtain ⟨hb,ha,hc,hd⟩ := read_step h x
  constructor
  · unfold leaves
    rw [ha,hc,hd]
    module
  · unfold value
    rw [hb,ha,hc,hd]
    unfold value
    ring

theorem cube (h : Triple q b a c d) (x : V) :
    three q b a c d x =
      x + leaves q a c d x + (value q b a c d x + q b x) • (b+b+a+c+d) := by
  unfold three
  rw [one_step h, (second h (cox q b a c d x)).1, (second h (cox q b a c d x)).2,
      (read_step h x).1,
      one_step h, (second h x).1, (second h x).2, one_step h]
  module

end StarKernel
