module

public import RankCompetition.TR05.GroupMinors

/-!
For a three-factor Segre, write the value and directional derivative
of the last two factors as matrices. Two coefficient coordinates
will be tested together. The first coefficient derivative uses a
different slope for each active pair.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

abbrev Node (A B : Type) := ((A → ℝ) × (A → ℝ)) × ((B → ℝ) × (B → ℝ))
abbrev Coeff := ℝ × ℝ
abbrev Gauge := ℝ × ℝ × ℝ × ℝ × ℝ

def base (z : Node A B) (x : A) (y : B) := z.1.1 x * z.2.1 y
def edge (z : Node A B) (x : A) (y : B) :=
  z.1.2 x * z.2.1 y + z.1.1 x * z.2.2 y

def radial (z : Node A B) (h : Coeff) (x : A) (y : B) :=
  h.1 * base z x y + h.2 * edge z x y

def first (z w : Node A B) (x : A) (y : B) :=
  w.1.1 x * z.2.1 y + z.1.1 x * w.2.1 y

def second (z w : Node A B) (x : A) (y : B) :=
  w.1.2 x * z.2.1 y + z.1.1 x * w.2.2 y +
    w.1.1 x * z.2.2 y + z.1.2 x * w.2.1 y

def entry (z w : Node A B) (u h : Coeff) (x : A) (y : B) :=
  radial z h x y + u.1 * first z w x y + u.2 * second z w x y

def check (a c : A) (b : B) (w : Node A B) : Gauge :=
  (w.1.1 a,w.2.1 b,w.1.2 a,w.1.2 c,w.2.2 b)

def rise (s : ℝ) (h : Bool) : Coeff := if h then (1,s) else (0,1)

@[simp] theorem entry_null (z w : Node A B) (h : Coeff) (x : A) (y : B) :
    entry z w 0 h x y = radial z h x y := by simp [entry]

@[simp] theorem entry_still (z : Node A B) (u h : Coeff) (x : A) (y : B) :
    entry z 0 u h x y = radial z h x y := by simp [entry,first,second]

@[simp] theorem radial_zero (z : Node A B) (x : A) (y : B) :
    radial z 0 x y = 0 := by simp [radial]

theorem entry_add (z w v : Node A B) (u h k : Coeff) (x : A) (y : B) :
    entry z (w+v) u (h+k) x y = entry z w u h x y + entry z v u k x y := by
  simp [entry,radial,first,second]
  ring

theorem entry_smul (z w : Node A B) (u h : Coeff) (x : A) (y : B) (c : ℝ) :
    entry z (c • w) u (c • h) x y = c * entry z w u h x y := by
  simp [entry,radial,first,second]
  ring

end RankCompetition.TR05.Twin
