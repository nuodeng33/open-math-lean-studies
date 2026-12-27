import SixthBranchRows
import SixthBranchForce
import Mathlib.FieldTheory.IsAlgClosed.Basic
import SixthBranchScalars
import Mathlib.Tactic.FinCases

/-! Both valuation cutoffs. The first is forced by the homogeneous
equations with labels zero. On its closed side the common face controls
the six coordinates that change weight. No integral assumption on u is
part of this argument. -/
namespace MF25.ReflectionSixthPacket.Lift
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {E R K Γ : Type} [Field E] [CommRing R]
    [Field K] [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation E Γ} {φ : R →+* E} {f : R →+* K}


open Reduction

def firstWeight (i : Fin 11) : ℕ :=
  match i.val with
  | 2 | 3 | 9 => 2
  | 4 => 4
  | 8 => 3
  | _ => 1

def extraWeight (i : Fin 6) : ℕ := if i.val=5 then 2 else 1

variable [Algebra ℚ R] [CharZero E] [CharZero K]

def shifted (y : R) (x : Column R) (i : Fin 6) : R :=
  match i.val with
  | 0 => x 0-algebraMap ℚ R (3/8)*y
  | 1 => x 1
  | 2 => x 5
  | 3 => x 6-algebraMap ℚ R (1/16)*y
  | 4 => x 7
  | _ => x 10

def augment {A : Type} (u : Column A) (z : Fin 6 → A) (i : Fin 11) : A :=
  match i.val with
  | 0 => z 0
  | 1 => z 1
  | 5 => z 2
  | 6 => z 3
  | 7 => z 4
  | 10 => z 5
  | _ => u i

def secondWeight (i : Fin 11) : ℕ :=
  match i.val with
  | 2 | 3 | 9 => 2
  | 8 => 3
  | 10 => 7
  | _ => 4

def translate (y Z : E) (x : Column E) (i : Fin 11) : E :=
  match i.val with
  | 0 => x 0-3*Z*y/8
  | 6 => x 6-Z*y/16
  | _ => x i

theorem compose_weights (y : R) (x : Column E) (Z : E)
    (u : Column R) (z : Fin 6 → R) (hx : Represents φ firstWeight x Z u)
    (hz : Represents φ extraWeight (φ ∘ shifted y u) (Z^3) z) :
    Represents φ secondWeight (translate (φ y) Z x) Z (augment u z) := by
  have h0 := hz 0
  have h3 := hz 3
  change φ (u 0-algebraMap ℚ R (3/8)*y)=(Z^3)^1*φ (z 0) at h0
  change φ (u 6-algebraMap ℚ R (1/16)*y)=(Z^3)^1*φ (z 3) at h3
  rw [left_const] at h0
  rw [right_const] at h3
  intro j
  fin_cases j
  · exact combine_first (x 0) Z (φ (u 0)) (φ y) (φ (z 0)) (hx 0) h0
  · exact combine_plain (x 1) Z (φ (u 1)) (φ (z 1)) (hx 1) (hz 1)
  · exact hx 2
  · exact hx 3
  · exact hx 4
  · exact combine_plain (x 5) Z (φ (u 5)) (φ (z 2)) (hx 5) (hz 2)
  · exact combine_next (x 6) Z (φ (u 6)) (φ y) (φ (z 3)) (hx 6) h3
  · exact combine_plain (x 7) Z (φ (u 7)) (φ (z 4)) (hx 7) (hz 4)
  · exact hx 8
  · exact hx 9
  · exact combine_last (x 10) Z (φ (u 10)) (φ (z 5)) (hx 10) (hz 5)

#print axioms compose_weights
end
end MF25.ReflectionSixthPacket.Lift
