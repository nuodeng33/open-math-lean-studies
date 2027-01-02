import RjLoss

namespace RankJump

def high (N m : ℕ) := (3*m-2*N+5)/4
def low (d m : ℕ) := (m+1)/2 - d
def first (N d m : ℕ) := min (high N m) (low d m) - 1

namespace Counts

variable {τ : Type} [Fintype τ] (t : Counts τ)

def Before := 2*t.m < t.N + t.dim + first t.N t.d t.m

def Plane :=
  5*(t.a+t.s) ≤ 3*t.N ∨
  4*(t.a+t.s) ≤ 2*t.N+t.cap ∨
  2*(t.a+t.s) ≤ t.N+t.cap ∨
  t.a+t.s ≤ t.cap

def Pencil :=
  3*t.a + 2*t.s + 2 ≤ 2*t.N ∨
  t.a+t.s ≤ t.cap ∨
  t.a ≤ 2*t.d ∨
  2*(t.a+t.s) ≤ t.N+t.cap ∨
  2*t.a+t.s+1 ≤ t.N+t.d

structure Faces : Prop where
  plane_rule : 3 ≤ t.z → t.Plane
  line_rule : t.z = 2 → t.Pencil

theorem near (h : t.Before) : t.m ≤ 2*t.dim := by
  have g := t.enough
  unfold Before first low at h
  omega

theorem grouped (h : t.Before) : 3*t.N < 4*(t.a+t.s)+4*t.cap := by
  have g := t.enough
  have b := t.large
  have a := t.cells
  have l := t.line
  have s := t.gap (t.near h)
  unfold charge at l
  unfold Before first RankJump.high at h
  omega

theorem no_plane (h : t.Before) : ¬t.Plane := by
  have a := t.grouped h
  have b := t.large
  unfold Plane
  omega

theorem no_line (h : t.Before) (e : t.z = 2) : ¬t.Pencil := by
  have g := t.enough
  have b := t.large
  have a := t.cells
  have l := t.line
  have s := t.grouped h
  have d := t.high
  unfold charge at l
  unfold Before first RankJump.high low at h
  unfold Pencil
  omega

theorem sharp (h : t.Before) (f : t.Faces) : t.N + t.dim + t.charge ≤ 2*t.m := by
  have a : ¬3 ≤ t.z := fun hz => t.no_plane h (f.plane_rule hz)
  have b : t.z ≠ 2 := fun hz => t.no_line h hz (f.line_rule hz)
  have d := t.line
  omega

end Counts
end RankJump
