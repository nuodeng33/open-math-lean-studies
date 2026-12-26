module

public import Fourteen.LimitPattern
public import Fourteen.ThirteenBasic
import Mathlib.Tactic.Ring

/-!
# Rational approximation of the thirteen-point model

The integer tables are obtained from the parameter t = (4+5u)/(8+8u).
After clearing positive denominators, every prescribed positive entry is at
least one. Only row 3, column 12 changes between the rational approximants and
the exact model. The general certificate and convergence proof are shared by
both sizes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Topology
open Fourteen

namespace Thirteen
namespace LimitFamily
open Fourteen.LimitFamily

def points : Fin 13 → Fin 5 → Quad :=
  ![![(8,16,8), (4,9,5), (8,16,8), (4,9,5), (-24,-48,-24)],
    ![(8,16,8), (8,16,8), (0,0,0), (16,32,16), (-20,-37,-17)],
    ![(0,0,0), (0,0,0), (1,2,1), (0,0,0), (0,0,0)],
    ![(12,25,13), (4,9,5), (8,16,8), (8,18,10), (-24,-48,-24)],
    ![(1,2,1), (0,0,0), (1,2,1), (0,0,0), (1,2,1)],
    ![(96,200,104), (96,200,104), (192,400,208), (64,128,64), (-432,-864,-429)],
    ![(1,2,1), (0,0,0), (0,0,0), (3,6,3), (0,0,0)],
    ![(0,0,0), (1,2,1), (0,0,0), (1,2,1), (0,0,0)],
    ![(24,50,26), (8,18,10), (48,100,52), (0,0,0), (-44,-87,-43)],
    ![(0,0,0), (0,0,0), (1,2,1), (4,8,4), (-1,-2,-1)],
    ![(0,0,0), (0,0,0), (0,0,0), (0,0,0), (1,2,1)],
    ![(0,0,0), (0,0,0), (0,0,0), (1,2,1), (0,0,0)],
    ![(0,0,0), (48,88,39), (192,352,156), (16,16,-1), (-144,-264,-117)]]

def forms : Fin 21 → Fin 5 → Quart :=
  ![![(1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0), (0,0,0,0,0)],
    ![(0,0,0,0,0), (0,0,0,0,0), (0,0,0,0,0), (1,4,6,4,1), (0,0,0,0,0)],
    ![(-336,-1464,-2385,-1722,-465), (2672,10984,16923,11582,2971), (16,72,121,90,25),
      (112,488,795,574,155), (320,1392,2264,1632,440)],
    ![(0,-4,-13,-14,-5), (-48,-184,-263,-166,-39), (8,34,54,38,10),
      (48,184,263,166,39), (0,0,0,0,0)],
    ![(2400,8936,12404,7606,1738), (-48,-184,-263,-166,-39), (608,2344,3372,2144,508),
      (48,184,263,166,39), (800,3080,4424,2808,664)],
    ![(-112,-488,-795,-574,-155), (400,1560,2277,1474,357), (48,216,363,270,75),
      (112,488,795,574,155), (64,272,432,304,80)],
    ![(0,0,0,0,0), (16,64,96,64,16), (4,17,27,19,5), (0,0,0,0,0), (4,17,27,19,5)],
    ![(-4,-17,-27,-19,-5), (-12,-49,-75,-51,-13), (4,17,27,19,5), (12,49,75,51,13), (0,0,0,0,0)],
    ![(-1,-4,-6,-4,-1), (-1,-4,-6,-4,-1), (1,4,6,4,1), (1,4,6,4,1), (0,0,0,0,0)],
    ![(0,0,0,0,0), (160,616,888,568,136), (112,440,651,430,107), (0,0,0,0,0), (64,256,384,256,64)],
    ![(32,148,255,194,55), (-48,-160,-189,-90,-13), (64,236,321,190,41),
      (48,160,189,90,13), (32,128,192,128,32)],
    ![(48,184,267,174,43), (32,104,120,56,8), (32,120,168,104,24),
      (0,0,0,0,0), (32,120,168,104,24)],
    ![(-4,-17,-27,-19,-5), (100,399,597,397,99), (0,0,0,0,0), (4,17,27,19,5), (16,68,108,76,20)],
    ![(512,1776,2264,1251,251), (1280,5424,8560,5965,1549), (0,0,0,0,0),
      (768,2800,3800,2275,507), (512,2048,3072,2048,512)],
    ![(544,1920,2506,1431,301), (1120,4320,6218,3956,938), (0,0,0,0,0),
      (96,368,526,332,78), (384,1472,2104,1328,312)],
    ![(-3,-12,-18,-12,-3), (1,4,6,4,1), (3,12,18,12,3), (1,4,6,4,1), (0,0,0,0,0)],
    ![(20,77,111,71,17), (0,0,0,0,0), (8,32,48,32,8), (0,0,0,0,0), (8,32,48,32,8)],
    ![(-12,-51,-81,-57,-15), (124,497,747,499,125), (0,0,0,0,0),
      (4,17,27,19,5), (16,68,108,76,20)],
    ![(-24,-102,-162,-114,-30), (204,819,1233,825,207), (0,0,0,0,0),
      (8,34,54,38,10), (24,102,162,114,30)]]

def data : Table 21 13 where
  points := points
  forms := forms
  mask := Thirteen.onFace
  row := 3
  col := 12
  weight := (1,4,6,4,1)

set_option maxHeartbeats 5000000 in
theorem verified : data.Verified := by decide

abbrev point := data.point
abbrev normal := data.normal
abbrev slack := data.slack
abbrev fixedEntries := data.fixedEntries

lemma regular {u : ℝ} (hu : 0 ≤ u) (f : Fin 21) (i : Fin 13)
    (hfi : ¬ (f = 3 ∧ i = 12)) :
    if Thirteen.onFace f i then slack u f i = 0 else 1 ≤ slack u f i :=
  Table.regular verified hu f i hfi

lemma exceptional (u : ℝ) :
    slack u 3 12 = (1 + u) ^ 4 * (16 + 16 * u - u ^ 2) := by
  have h := Table.exceptional verified u
  change slack u 3 12 = quart u (1,4,6,4,1) * _ at h
  rw [h]
  congr 1
  norm_num [quart]
  ring

theorem interval {u : ℝ} (hu : 0 ≤ u) (hu' : u < endpoint) :
    fixedEntries (point u) (normal u) ∧ 0 < slack u 3 12 :=
  Table.interval verified hu hu'

theorem limit_pattern : Thirteen.Pattern (point endpoint) (asForm ∘ normal endpoint) :=
  Table.limit_pattern verified

lemma rational (u : ℚ) :
    (∀ i k, ∃ r : ℚ, (r : ℝ) = point u i k) ∧
    ∀ f k, ∃ r : ℚ, (r : ℝ) = normal u f k :=
  data.rational u

end LimitFamily

open Fourteen.LimitFamily (asForm)

/-- Both rational factors converge, with exactly one prescribed zero approached
through positive values. The other positive entries remain at least one. -/
theorem approximants :
    ∃ (p : ℕ → Fin 13 → Vec) (v : ℕ → Fin 21 → Vec)
      (p₀ : Fin 13 → Vec) (v₀ : Fin 21 → Vec),
      (∀ n, (∀ i k, ∃ r : ℚ, (r : ℝ) = p n i k) ∧
        (∀ f k, ∃ r : ℚ, (r : ℝ) = v n f k) ∧
        LimitFamily.fixedEntries (p n) (v n) ∧ 0 < asForm (v n 3) (p n 12)) ∧
      Tendsto p atTop (𝓝 p₀) ∧ Tendsto v atTop (𝓝 v₀) ∧
      Tendsto (fun n ↦ asForm (v n 3) (p n 12)) atTop (𝓝 0) ∧
      Thirteen.Pattern p₀ (asForm ∘ v₀) :=
  LimitFamily.data.approximants LimitFamily.verified

end Thirteen
