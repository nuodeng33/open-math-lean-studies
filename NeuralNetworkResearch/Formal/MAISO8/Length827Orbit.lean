import MAISO8.Length827Bridge

namespace Length827Bridge
open Length827Trap

/-- The strict gate convention gives an admissible weak assignment. -/
def active (w : Vec) : Mask := fun c p => decide (0 < gate c p w)

theorem active_weak (w : Vec) : Weak (active w) w := by
  intro c p _
  simp only [active, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

def advance (w : Vec) := secondStep (firstStep (active w) w)

def orbit (w : Vec) : Nat → Vec
  | 0 => w
  | n+1 => advance (orbit w n)

def side (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => !(side b n)

/-- Arbitrarily many pairs of the homogeneous limit map (3), not GD. -/
theorem orbit_inside {w : Vec} {b : Bool} (h : InRegion b w) (n : Nat) :
    InRegion (side b n) (orbit w n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (transfer ih (active_weak _)).2.2.2.2.1

theorem orbit_full {w : Vec} {b : Bool} (h : InRegion b w) (n : Nat) :
    ∀ c p, Tie c p → active (firstStep (active (orbit w n)) (orbit w n)) c p = true :=
  forced_full (orbit_inside h n) (active_weak _) (active_weak _)

/-- Both starting sides are inhabited, including strict interior points.
The two positive-start polygons visited consecutively are disjoint. -/
theorem trapped_orbit (b : Bool) :
    ∃ w, Strict (region b) w ∧ ∀ n, InRegion (side b n) (orbit w n) ∧
      orbit w n ≠ orbit w (n+1) := by
  obtain ⟨w, hz, hs⟩ := interior b
  have h : InRegion b w := ⟨hz, fun a ha => Int.le_of_lt (hs a ha)⟩
  refine ⟨w, hs, fun n => ⟨orbit_inside h n, ?_⟩⟩
  intro eq
  have a := orbit_inside h n
  have c := orbit_inside h (n+1)
  rw [← eq, side] at c
  cases e : side b n <;> rw [e] at a c
  · exact disjoint _ ⟨a,c⟩
  · exact disjoint _ ⟨c,a⟩

#print axioms active_weak
#print axioms orbit_inside
#print axioms orbit_full
#print axioms trapped_orbit
end Length827Bridge
