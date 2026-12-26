module

public import Fourteen.LimitPattern
import Mathlib.Tactic.Ring

/-!
# Rational approximation of the fourteen-point model

The integer tables are obtained from the parameter t = (4+5u)/(8+8u).
After clearing positive denominators, every prescribed positive entry is at
least one. Only row 16, column 13 changes between the rational approximants and
the exact model. The general certificate and convergence proof are shared by
both sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Topology

namespace Fourteen
namespace LimitFamily

def points : Fin 14 → Fin 5 → Quad :=
  ![![(8,16,8), (4,9,5), (8,16,8), (-16,-32,-16), (-32,-64,-32)],
    ![(1,2,1), (1,2,1), (0,0,0), (-2,-4,-2), (-1,-2,-1)],
    ![(0,0,0), (0,0,0), (1,2,1), (0,0,0), (0,0,0)],
    ![(12,25,13), (4,9,5), (8,16,8), (-12,-23,-11), (-36,-73,-37)],
    ![(1,2,1), (0,0,0), (1,2,1), (9,18,9), (-4,-8,-4)],
    ![(4,9,5), (4,9,5), (8,16,8), (-24,-50,-26), (-24,-46,-22)],
    ![(1,2,1), (0,0,0), (0,0,0), (0,0,0), (0,0,0)],
    ![(0,0,0), (1,2,1), (0,0,0), (0,0,0), (0,0,0)],
    ![(48,112,65), (16,40,25), (96,200,104), (240,392,147), (-288,-576,-286)],
    ![(0,0,0), (0,0,0), (1,2,1), (-2,-4,-2), (1,2,1)],
    ![(1,2,1), (0,0,0), (0,0,0), (-1,-2,-1), (1,2,1)],
    ![(0,0,0), (0,0,0), (0,0,0), (1,2,1), (0,0,0)],
    ![(0,0,0), (0,0,0), (0,0,0), (0,0,0), (1,2,1)],
    ![(0,0,0), (16,32,15), (64,128,64), (-128,-256,-128), (-64,-80,-16)]]

def forms : Fin 20 → Fin 5 → Quart :=
  ![![(1,4,6,4,1), (0,0,0,0,0), (3,12,18,12,3), (0,0,0,0,0), (1,4,6,4,1)],
    ![(0,0,0,0,0), (24,96,144,96,24), (36,141,207,135,33), (8,32,48,32,8), (8,32,48,32,8)],
    ![(24,102,162,114,30), (0,0,0,0,0), (48,192,288,192,48), (4,19,33,25,7), (16,64,96,64,16)],
    ![(4,17,27,19,5), (72,288,432,288,72), (0,0,0,0,0), (4,17,27,19,5), (8,34,54,38,10)],
    ![(4608,19456,30272,20480,5050), (33792,107264,120768,55056,7760), (0,0,0,0,0),
      (2048,7168,8832,4352,640), (4352,15744,20544,11304,2155)],
    ![(32,144,242,180,50), (256,928,1248,736,160), (0,0,0,0,0),
      (16,64,95,62,15), (32,128,190,124,30)],
    ![(704,3152,5284,3931,1095), (4224,20416,36168,27984,8008), (1152,4576,6712,4298,1010),
      (192,976,1828,1499,455), (896,4128,7112,5430,1550)],
    ![(0,0,0,0,0), (40,160,240,160,40), (4,17,27,19,5), (4,17,27,19,5), (4,17,27,19,5)],
    ![(8,34,54,38,10), (0,0,0,0,0), (8,26,30,14,2), (0,0,0,0,0), (4,15,21,13,3)],
    ![(0,0,0,0,0), (1,4,6,4,1), (4,16,24,16,4), (0,0,0,0,0), (1,4,6,4,1)],
    ![(2,8,12,8,2), (0,0,0,0,0), (2,8,12,8,2), (1,4,6,4,1), (0,0,0,0,0)],
    ![(1,4,6,4,1), (1,4,6,4,1), (2,8,12,8,2), (1,4,6,4,1), (0,0,0,0,0)],
    ![(0,0,0,0,0), (0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (84,337,507,339,85), (0,0,0,0,0), (4,17,27,19,5), (8,34,54,38,10)],
    ![(0,0,0,0,0), (1632,6880,10850,7588,1986), (0,0,0,0,0),
      (64,288,484,360,100), (144,648,1089,810,225)],
    ![(0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(64,288,484,360,100), (96,320,378,180,26), (0,0,0,0,0), (0,0,0,0,0), (16,72,121,90,25)],
    ![(1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (2640,10864,16755,11478,2947), (144,536,741,450,101),
      (112,488,795,574,155), (288,1232,1974,1404,374)],
    ![(16,64,96,64,16), (0,0,0,0,0), (4,13,15,7,1), (0,0,0,0,0), (4,16,24,16,4)]]

def data : Table 20 14 where
  points := points
  forms := forms
  mask := Fourteen.onFace
  row := 16
  col := 13
  weight := (32,112,138,68,10)

set_option maxHeartbeats 5000000 in
theorem verified : data.Verified := by decide

abbrev point := data.point
abbrev normal := data.normal
abbrev slack := data.slack
abbrev fixedEntries := data.fixedEntries

lemma regular {u : ℝ} (hu : 0 ≤ u) (f : Fin 20) (i : Fin 14)
    (hfi : ¬ (f = 16 ∧ i = 13)) :
    if Fourteen.onFace f i then slack u f i = 0 else 1 ≤ slack u f i :=
  Table.regular verified hu f i hfi

lemma exceptional (u : ℝ) :
    slack u 16 13 = 2 * (4 + 5 * u) * (4 + u) * (1 + u) ^ 2 * (16 + 16 * u - u ^ 2) := by
  have h := Table.exceptional verified u
  change slack u 16 13 = quart u (32,112,138,68,10) * _ at h
  rw [h]
  congr 1
  norm_num [quart]
  ring

theorem interval {u : ℝ} (hu : 0 ≤ u) (hu' : u < endpoint) :
    fixedEntries (point u) (normal u) ∧ 0 < slack u 16 13 :=
  Table.interval verified hu hu'

theorem limit_pattern : Fourteen.Pattern (point endpoint) (asForm ∘ normal endpoint) :=
  Table.limit_pattern verified

lemma rational (u : ℚ) :
    RatVec (point u) ∧
    ∀ f k, ∃ r : ℚ, (r : ℝ) = normal u f k :=
  data.rational u

end LimitFamily

open LimitFamily

/-- Both rational factors converge, with exactly one prescribed zero approached
through positive values. The other positive entries remain at least one. -/
theorem approximants :
    ∃ (p : ℕ → Fin 14 → Vec) (v : ℕ → Fin 20 → Vec)
      (p₀ : Fin 14 → Vec) (v₀ : Fin 20 → Vec),
      (∀ n, RatVec (p n) ∧
        (∀ f k, ∃ r : ℚ, (r : ℝ) = v n f k) ∧
        LimitFamily.fixedEntries (p n) (v n) ∧ 0 < asForm (v n 16) (p n 13)) ∧
      Tendsto p atTop (𝓝 p₀) ∧ Tendsto v atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ asForm (v n 16) (p n 13)) atTop (𝓝 0) ∧
      Fourteen.Pattern p₀ (asForm ∘ v₀) :=
  LimitFamily.data.approximants LimitFamily.verified

end Fourteen
