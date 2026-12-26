module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
Two slices of the linearization of a mixed join. The row and column sets
can have arbitrary additional coordinates. The only spectral input is
that the slopes of the ordinary terms are distinct and nonzero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Pencil

variable {T I J : Type} [DecidableEq I] [DecidableEq J]

def mark (i j : I) : ℝ := if i=j then 1 else 0

structure Frame (T I J : Type) where
  s : Finset T
  o : I
  p : I
  z : J
  q : J
  op : o ≠ p
  zq : z ≠ q
  f : T → I
  g : T → J
  w : T → ℝ
  fi : Function.Injective f
  gi : Function.Injective g
  wi : Function.Injective w
  fo : ∀ l ∈ s, f l ≠ o
  fp : ∀ l ∈ s, f l ≠ p
  gz : ∀ l ∈ s, g l ≠ z
  gq : ∀ l ∈ s, g l ≠ q
  wn : ∀ l ∈ s, w l ≠ 0

structure Motion (T I J : Type) where
  a : ℝ
  b : ℝ
  c : ℝ
  x : I → ℝ
  y : J → ℝ
  u : I → ℝ
  v : J → ℝ
  A : T → ℝ
  B : T → ℝ
  P : T → I → ℝ
  Q : T → J → ℝ

namespace Frame
variable (H : Frame T I J) (D : Motion T I J)

def L (l : T) (i : I) := mark i H.o + mark i (H.f l)
def R (l : T) (j : J) := mark j H.z + mark j (H.g l)

def row (l : T) (i : I) (j : J) :=
  D.P l i * H.R l j + H.L l i * D.Q l j

def low (l : T) (i : I) (j : J) :=
  D.A l * H.L l i * H.R l j + H.row D l i j

def high (l : T) (i : I) (j : J) :=
  D.B l * H.L l i * H.R l j + H.w l * H.row D l i j

def slice0 (i : I) (j : J) :=
  D.a * mark i H.o * mark j H.z + D.x i * mark j H.z + mark i H.o * D.y j +
  D.u i * mark j H.q + mark i H.p * D.v j + ∑ l ∈ H.s, H.low D l i j

def slice1 (i : I) (j : J) :=
  D.b * mark i H.o * mark j H.z + D.c * (mark i H.p * mark j H.z + mark i H.o * mark j H.q) +
  D.u i * mark j H.z + mark i H.o * D.v j + ∑ l ∈ H.s, H.high D l i j

structure Null : Prop where
  xo : D.x H.o = 0
  yz : D.y H.z = 0
  uo : D.u H.o = 0
  vz : D.v H.z = 0
  po : ∀ l ∈ H.s, D.P l H.o = 0
  qz : ∀ l ∈ H.s, D.Q l H.z = 0
  lo : ∀ i j, H.slice0 D i j = 0
  hi : ∀ i j, H.slice1 D i j = 0

omit [DecidableEq J] in
theorem L_at {l : T} (hl : l ∈ H.s) : H.L l (H.f l) = 1 := by simp [L,mark,H.fo l hl]
omit [DecidableEq I] in
theorem R_at {l : T} (hl : l ∈ H.s) : H.R l (H.g l) = 1 := by simp [R,mark,H.gz l hl]
omit [DecidableEq J] in
theorem L_else {l : T} (hl : l ∈ H.s) {k : T} (hk : k ≠ l) : H.L k (H.f l) = 0 := by
  simp [L,mark,H.fo l hl,show H.f l ≠ H.f k from fun h => hk (H.fi h.symm)]
omit [DecidableEq I] in
theorem R_else {l : T} (hl : l ∈ H.s) {k : T} (hk : k ≠ l) : H.R k (H.g l) = 0 := by
  simp [R,mark,H.gz l hl,show H.g l ≠ H.g k from fun h => hk (H.gi h.symm)]

/-- Apply the two equations away from both distinguished axes. -/
theorem off_diag (h : H.Null D) {l k : T} (hl : l ∈ H.s) (hk : k ∈ H.s) (hne : l ≠ k) :
    D.P k (H.f l) = 0 ∧ D.Q l (H.g k) = 0 := by
  classical
  have a := h.lo (H.f l) (H.g k)
  have b := h.hi (H.f l) (H.g k)
  simp only [slice0,slice1,mark,H.fo l hl,H.fp l hl,H.gz k hk,H.gq k hk,
    ite_false,mul_zero,zero_mul,zero_add,add_zero] at a b
  have hk' : k ∈ H.s.erase l := mem_erase.mpr ⟨hne.symm,hk⟩
  have ha (t : T) (ht : t ∈ (H.s.erase l).erase k) : H.low D t (H.f l) (H.g k) = 0 := by
    simp [low,row,H.L_else hl (mem_erase.mp (mem_erase.mp ht).2).1,H.R_else hk (mem_erase.mp ht).1]
  have hb (t : T) (ht : t ∈ (H.s.erase l).erase k) : H.high D t (H.f l) (H.g k) = 0 := by
    simp [high,row,H.L_else hl (mem_erase.mp (mem_erase.mp ht).2).1,H.R_else hk (mem_erase.mp ht).1]
  rw [←add_sum_erase _ _ hl,←add_sum_erase _ _ hk',sum_eq_zero ha] at a
  rw [←add_sum_erase _ _ hl,←add_sum_erase _ _ hk',sum_eq_zero hb] at b
  simp [low,high,row,H.L_at hl,H.R_at hk,H.L_else hl hne.symm,H.R_else hk hne] at a b
  have hp : D.P k (H.f l) = 0 :=
    (mul_eq_zero.mp (show (H.w k - H.w l) * D.P k (H.f l) = 0 by
      linear_combination b - H.w l * a)).resolve_left (sub_ne_zero.mpr (fun e => hne (H.wi e.symm)))
  exact ⟨hp,by linarith⟩

end Frame
end RankCompetition.TR05.Pencil
