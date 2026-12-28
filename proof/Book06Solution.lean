module

public import Ch6Upper.Seven42Universal
public import Ch6Upper.Eight55Analytic
public import Ch6Upper.TypicalCostActual
public import CubicFreeLine

public import ActualClassification
public import Ch6Upper.ChartDensity44
public import Ch6Upper.Plane56JointEstimate
public import Ch6Upper.Plane56SectionOriginal

@[expose] public section

noncomputable section
namespace Book06.CubicLine
open Polynomial Ch6Upper.Dyadic224

noncomputable def cL {n : ℕ} (z : VecN n) (h0 : 0 < n) (h1 : 1 < n) : ℝ[X] :=
  X ^ 4 + C (z ⟨0, h0⟩) * X ^ 2 + C (z ⟨1, h1⟩) * X

noncomputable def cH {n : ℕ} (z : VecN n) (h7 : 7 < n) : ℝ[X] :=
  X ^ 8 +
    C (z ⟨2, lt_of_le_of_lt (by decide : 2 ≤ 7) h7⟩) * X ^ 6 + C (z ⟨3, lt_of_le_of_lt (by decide : 3 ≤ 7) h7⟩) * X ^ 5 +
    C (z ⟨4, lt_of_le_of_lt (by decide : 4 ≤ 7) h7⟩) * X ^ 4 + C (z ⟨5, lt_of_le_of_lt (by decide : 5 ≤ 7) h7⟩) * X ^ 3 +
    C (z ⟨6, lt_of_le_of_lt (by decide : 6 ≤ 7) h7⟩) * X ^ 2 + C (z ⟨7, h7⟩) * X

noncomputable def cT {n : ℕ} (z : VecN n) (h7 : 7 < n) : ℝ[X] :=
  cH z h7 * cL z (lt_of_le_of_lt (by decide : 0 ≤ 7) h7) (lt_of_le_of_lt (by decide : 1 ≤ 7) h7)

noncomputable def cM {n : ℕ} (z : VecN n) (h11 : 11 < n) : ℝ[X] :=
  cT z (lt_of_le_of_lt (by decide : 7 ≤ 11) h11) +
    C (z ⟨8, lt_of_le_of_lt (by decide : 8 ≤ 11) h11⟩) * cH z (lt_of_le_of_lt (by decide : 7 ≤ 11) h11) +
    C (z ⟨9, lt_of_le_of_lt (by decide : 9 ≤ 11) h11⟩) * X ^ 4 + C (z ⟨10, lt_of_le_of_lt (by decide : 10 ≤ 11) h11⟩) * X ^ 2 + C (z ⟨11, h11⟩) * X

noncomputable def cR {n : ℕ} (z : VecN n) (h14 : 14 < n) : ℝ[X] :=
  cH z (lt_of_le_of_lt (by decide : 7 ≤ 14) h14) +
    C (z ⟨12, lt_of_le_of_lt (by decide : 12 ≤ 14) h14⟩) * X ^ 4 + C (z ⟨13, lt_of_le_of_lt (by decide : 13 ≤ 14) h14⟩) * X ^ 2 + C (z ⟨14, h14⟩) * X

noncomputable def cN {n : ℕ} (z : VecN n) (h18 : 18 < n) : ℝ[X] :=
  C (z ⟨15, lt_of_le_of_lt (by decide : 15 ≤ 18) h18⟩) * cH z (lt_of_le_of_lt (by decide : 7 ≤ 18) h18) +
    C (z ⟨16, lt_of_le_of_lt (by decide : 16 ≤ 18) h18⟩) * X ^ 4 + C (z ⟨17, lt_of_le_of_lt (by decide : 17 ≤ 18) h18⟩) * X ^ 2 + C (z ⟨18, h18⟩) * X

noncomputable def cK {n : ℕ} (z : VecN n) (h22 : 22 < n) : ℝ[X] :=
  C (z ⟨19, lt_of_le_of_lt (by decide : 19 ≤ 22) h22⟩) * cH z (lt_of_le_of_lt (by decide : 7 ≤ 22) h22) +
    C (z ⟨20, lt_of_le_of_lt (by decide : 20 ≤ 22) h22⟩) * X ^ 4 + C (z ⟨21, lt_of_le_of_lt (by decide : 21 ≤ 22) h22⟩) * X ^ 2 + C (z ⟨22, h22⟩) * X

noncomputable def cA {n : ℕ} (z : VecN n) (h23 : 23 < n) : ℝ[X] :=
  cM z (lt_of_le_of_lt (by decide : 11 ≤ 23) h23) ^ 2 - cN z (lt_of_le_of_lt (by decide : 18 ≤ 23) h23) ^ 2 +
    C (z ⟨23, h23⟩) * (cR z (lt_of_le_of_lt (by decide : 14 ≤ 23) h23) ^ 2 - cK z (lt_of_le_of_lt (by decide : 22 ≤ 23) h23) ^ 2)

noncomputable def cB {n : ℕ} (z : VecN n) (h22 : 22 < n) : ℝ[X] :=
  cM z (lt_of_le_of_lt (by decide : 11 ≤ 22) h22) * cR z (lt_of_le_of_lt (by decide : 14 ≤ 22) h22) - cN z (lt_of_le_of_lt (by decide : 18 ≤ 22) h22) * cK z (h22)

/-! ### 2. The Three Charts `(6, 32, 31)`, `(7, 44, 43)`, `(8, 56, 55)` -/

noncomputable def cubic6Poly (z : VecN 31) : ℝ[X] :=
  let H := cH z (by decide)
  let T := cT z (by decide)
  let M := cM z (by decide)
  let R := cR z (by decide)
  let N := cN z (by decide)
  let P := (M + N) * (M - N)
  let F := P + C (z 20) * T + C (z 21) * H + C (z 22) * X ^ 4 + C (z 23) * X ^ 2 + C (z 24) * X
  let G := R + C (z 19)
  F * G + C (z 25) * T + C (z 26) * H + C (z 27) * X ^ 4 + C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)

noncomputable def cubic6Map (z : VecN 31) : VecN 31 :=
  fun i => (cubic6Poly z - X ^ 3).coeff i.val

noncomputable def cubic7Poly (z : VecN 43) : ℝ[X] :=
  let H := cH z (by decide)
  let T := cT z (by decide)
  let A := cA z (by decide)
  let B := cB z (by decide)
  let F := A + C (z 24) * B + C (z 25) * T + C (z 26) * H + C (z 27) * X ^ 4 +
    C (z 28) * X ^ 2 + C (z 29) * X + C (z 30)
  let G := B + C (z 31) * T + C (z 32) * H + C (z 33) * X ^ 4 +
    C (z 34) * X ^ 2 + C (z 35) * X + C (z 36)
  F * G + C (z 37) * T + C (z 38) * H + C (z 39) * X ^ 4 +
    C (z 40) * X ^ 2 + C (z 41) * X + C (z 42)

noncomputable def cubic7Map (z : VecN 43) : VecN 43 :=
  fun i => (cubic7Poly z - X ^ 3).coeff i.val

noncomputable def cubic8Poly (z : VecN 55) : ℝ[X] :=
  let H := cH z (by decide)
  let T := cT z (by decide)
  let A := cA z (by decide)
  let B := cB z (by decide)
  let F0 := A + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
    C (z 27) * H + C (z 28) * T + C (z 29) * B
  let G0 := B + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
    C (z 33) * H + C (z 34) * T
  let Z := F0 * G0
  let P0 := Z + C (z 35) * X + C (z 36) * X ^ 2 + C (z 37) * X ^ 4 +
    C (z 38) * H + C (z 39) * T + C (z 40) * B + C (z 41) * A
  let Q0 := T + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 + C (z 45) * H
  P0 * Q0 + C (z 46) * X + C (z 47) * X ^ 2 + C (z 48) * X ^ 4 +
    C (z 49) * H + C (z 50) * T + C (z 51) * B + C (z 52) * A + C (z 53) * Z + C (z 54)

noncomputable def cubic8Map (z : VecN 55) : VecN 55 :=
  fun i => (cubic8Poly z - X ^ 3).coeff i.val

end Book06.CubicLine

namespace Book06.CubicLine.FreeRows
open Polynomial MultiplicationBudget Ch6Upper.Dyadic224

def TwoTails (r m : ℕ) (poly : VecN (r - 1) → ℝ[X])
    (F : VecN (r - 1) → VecN (r - 1)) (guard : VecN (r - 1) → Prop) : Prop :=
  ∀ P : ℝ[X], P.natDegree = r →
    ∃ M : ℝ, 0 < M ∧ ∃ a t : ℝ, a ≠ 0 ∧ ∃ (sLine : ℝ → ℝ) (zLine : ℝ → VecN (r - 1)),
    ∀ c : ℝ, M ≤ |c| →
      sLine c ≠ 0 ∧ AnalyticAt ℝ sLine c ∧ AnalyticAt ℝ zLine c ∧ guard (zLine c) ∧
      Function.Bijective (fderiv ℝ F (zLine c)) ∧
      C a * (C ((sLine c)^r) * (poly (zLine c)).comp (C (sLine c)⁻¹ * X)).comp (X+C (-t)) =
        P + C c * X ^ 3 ∧
      Computes (inputs ℝ) m (P + C c * X ^ 3)

/-- At degree 32, every cubic line admits regular analytic lifts for both sufficiently large signs with budget 6. -/
theorem cubic6_two_tails :
    TwoTails 32 6 cubic6Poly cubic6Map (fun _ => True) := by
  exact Ch6Upper.CubicLine.FreeRows.cubic6_two_tails

/-- At degree 44, every cubic line admits regular analytic lifts for both sufficiently large signs with budget 7. -/
theorem cubic7_two_tails :
    TwoTails 44 7 cubic7Poly cubic7Map (fun z => 3 < z 23) := by
  exact Ch6Upper.CubicLine.FreeRows.cubic7_two_tails

/-- At degree 56, every cubic line admits regular analytic lifts for both sufficiently large signs with budget 8. -/
theorem cubic8_two_tails :
    TwoTails 56 8 cubic8Poly cubic8Map (fun z => 1 / 8 < z 23) := by
  exact Ch6Upper.CubicLine.FreeRows.cubic8_two_tails

end Book06.CubicLine.FreeRows

end



noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
namespace Book06.Quartic
open Polynomial Set Metric MF25.ChapterSix.HistoryJets
abbrev P := Polynomial ℝ
abbrev Parameters := ℕ → ℕ → ℕ → ℝ
/-- Start with the constant coefficient and add the listed terms in order.
The index of a register identifies its weight, including in a cancellation. -/
def mix (w : ℕ → ℝ) (xs : List (ℕ × P)) : P :=
  xs.foldl (fun s z => s + C (w z.1) * z.2) (C (w 0) * 1)
def square (v : Parameters) : P := (X + C (v 1 0 0)) * (X + C (v 1 1 0))
def fourth (v : Parameters) : P :=
  (square v + (C (v 2 0 0) + C (v 2 0 1) * X)) *
  (square v + (C (v 2 1 0) + C (v 2 1 1) * X))
/-! ### The 21 horizontal and 11 tilted polynomial programs
Each subscript indicates the degree slot. The first two products are shared
by the templates. An explicit subtraction retains a lower register after
cancellation. The last line is a free readout of all available registers. -/
def h17 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + (mix (v 6 1) [(1,X),(2,p2),(4,p4)] + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * p8))) - p24
  let p32 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(32,p32),(56,p56)]
def h18 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p16 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p32 := (p16 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p16 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p24 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p16 + (mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)] + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p32
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(32,p32),(56,p56)]
def h22 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p16 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p8 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p24 := (p16 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  let p28 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) *
    (p24 + ((mix (v 7 1) [(1,X),(2,p2),(4,p4)] +
      (C (((v 6 0 8 + v 6 1 8) - (v 7 0 8)) + (v 6 0 16 * v 6 1 16 - v 7 0 16 * ((v 6 0 16 + v 6 1 16) - (v 7 0 16)))) * p8)) +
      (C ((v 6 0 16 + v 6 1 16) - (v 7 0 16)) * p16))) - p48
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(24,p24),(28,p28),(48,p48),(56,p56)]
def h23 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + (mix (v 6 1) [(1,X),(2,p2),(4,p4)] + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * p8))) - p24
  let p40 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(40,p40),(56,p56)]
def h24 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + (mix (v 6 1) [(1,X),(2,p2),(4,p4)] + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * p8))) - p24
  let p28 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(28,p28),(56,p56)]
def h25 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p16 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p16 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p24 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(24,p24),(28,p28),(56,p56)]
def h28 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p16 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p8 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p20 := (p16 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p40 := (p20 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) * (p20 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) - p40
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20),(36,p36)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20),(36,p36),(40,p40),(56,p56)]
def h29 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p16 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p8 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p20 := (p16 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p40 := (p20 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) * (p20 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)]) - p40
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(16,p16),(20,p20),(36,p36),(40,p40),(56,p56)]
def h30 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 6 1) [(1,X),(2,p2),(4,p4)]) - p20
  let p40 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20),(40,p40),(56,p56)]
def h31 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p16 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 6 1) [(1,X),(2,p2),(4,p4)]) - p20
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(16,p16),(20,p20),(36,p36),(56,p56)]
def h35 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p36 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p24 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) - p48
  let p56 := (p48 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(36,p36)]) *
    (p8 + mix (v 8 1) [(1,X),(2,p2),(4,p4)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(36,p36),(48,p48),(56,p56)]
def h36 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p32 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p24 + (mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)] + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p48
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(32,p32),(48,p48),(56,p56)]
def h37 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p48 := (p24 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p24 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p28 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p24 + ((mix (v 7 1) [(1,X),(2,p2),(4,p4)] + (C ((v 6 0 8 + v 6 1 8) - (v 7 0 8)) * p8)) + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p48
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(24,p24),(28,p28),(48,p48),(56,p56)]
def h38 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p48 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) *
    (p24 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  let p56 := (p48 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p8 + mix (v 8 1) [(1,X),(2,p2),(4,p4)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(48,p48),(56,p56)]
def h39 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p44 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p44 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p12 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(44,p44),(56,p56)]
def h40 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p36 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(36,p36),(56,p56)]
def h41 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p32 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) * (p8 + mix (v 7 1) [(1,X),(2,p2),(4,p4)])
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(32,p32),(56,p56)]
def h42 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p32 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p12 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(32,p32),(56,p56)]
def h43 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p28 := (p24 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) * (p4 + mix (v 7 1) [(1,X),(2,p2)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(28,p28),(56,p56)]
def h44 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p20 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8)]) - p24
  let p28 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p8 + mix (v 7 1) [(1,X),(2,p2),(4,p4)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(24,p24),(28,p28),(56,p56)]
def h46 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p40 := (p20 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p20 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p28 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p20 + (mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8)] + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * p12))) - p40
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(20,p20),(28,p28),(40,p40),(56,p56)]
def t32 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p8 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p2 + mix (v 4 1) [(1,X)])
  let p16 := (p8 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p8 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p32 := (p16 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) * (p16 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)])
  let p24 := (p16 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) - p32
  let p56 := (p32 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(16,p16),(24,p24)]) *
    (p24 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(16,p16),(24,p24),(32,p32),(56,p56)]
def t45 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p24 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p12 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(8,p8)])
  let p14 := (p12 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8)]) *
    (p12 + ((mix (v 6 1) [(1,X),(2,p2)] +
      (C (((((v 5 0 4) + (v 5 1 4) - (v 6 0 4))) + ((v 5 0 8)*(v 5 1 8) - (v 6 0 8)*(((v 5 0 8) + (v 5 1 8) - (v 6 0 8)))))) * p4)) +
      (C (((v 5 0 8) + (v 5 1 8) - (v 6 0 8))) * p8))) - p24
  let p28 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(24,p24),(28,p28),(56,p56)]
def t47 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p12 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p14 := (p12 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p2 + mix (v 5 1) [(1,X)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)])
  let p26 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(26,p26)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(26,p26)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(12,p12),(14,p14),(26,p26),(28,p28),(56,p56)]
def t48 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p8 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p4 + mix (v 3 1) [(1,X),(2,p2)])
  let p10 := (p8 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p2 + mix (v 4 1) [(1,X)])
  let p14 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(8,p8)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)])
  let p24 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(8,p8),(10,p10),(14,p14),(24,p24),(28,p28),(56,p56)]
def t49 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p8 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p2 + mix (v 4 1) [(1,X)])
  let p14 := (p8 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p6 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)])
  let p22 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(14,p14),(22,p22)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(14,p14),(22,p22)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(8,p8),(14,p14),(22,p22),(28,p28),(56,p56)]
def t52 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p10 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p16 := (p10 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6)]) - p20
  let p40 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)]) *
    (p20 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)])
  let p56 := (p40 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20)]) *
    (p16 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20),(40,p40),(56,p56)]
def t53 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p10 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p20 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p16 := (p10 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p10 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6)]) - p20
  let p36 := (p20 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)]) *
    (p16 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)])
  let p56 := (p36 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20)]) *
    (p20 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(16,p16),(20,p20),(36,p36),(56,p56)]
def t54 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p10 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p14 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)])
  let p24 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(10,p10),(14,p14),(24,p24),(28,p28),(56,p56)]
def t55 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p6 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (p2 + mix (v 3 1) [(1,X)])
  let p7 := (p6 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (X + mix (v 4 1) [])
  let p14 := (p7 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(6,p6)]) * (p7 + mix (v 5 1) [(1,X),(2,p2),(4,p4),(6,p6)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)])
  let p21 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7),(14,p14),(21,p21)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7),(14,p14),(21,p21)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(6,p6),(7,p7),(14,p14),(21,p21),(28,p28),(56,p56)]
def t56 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p5 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (X + mix (v 3 1) [])
  let p10 := (p5 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p5 + mix (v 4 1) [(1,X),(2,p2),(4,p4)])
  let p14 := (p10 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(5,p5)]) * (p4 + mix (v 5 1) [(1,X),(2,p2)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)])
  let p24 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10),(14,p14),(24,p24)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10),(14,p14),(24,p24)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(5,p5),(10,p10),(14,p14),(24,p24),(28,p28),(56,p56)]
def t57 (v : Parameters) : P :=
  let p2 := square v; let p4 := fourth v
  let p5 := (p4 + mix (v 3 0) [(1,X),(2,p2)]) * (X + mix (v 3 1) [])
  let p9 := (p5 + mix (v 4 0) [(1,X),(2,p2),(4,p4)]) * (p4 + mix (v 4 1) [(1,X),(2,p2)])
  let p14 := (p9 + mix (v 5 0) [(1,X),(2,p2),(4,p4),(5,p5)]) * (p5 + mix (v 5 1) [(1,X),(2,p2),(4,p4)])
  let p28 := (p14 + mix (v 6 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)]) * (p14 + mix (v 6 1) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)])
  let p23 := (p14 + mix (v 7 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)]) *
    (p14 + mix (v 7 1) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9)]) - p28
  let p56 := (p28 + mix (v 8 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9),(14,p14),(23,p23)]) *
    (p28 + mix (v 8 1) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9),(14,p14),(23,p23)])
  mix (v 9 0) [(1,X),(2,p2),(4,p4),(5,p5),(9,p9),(14,p14),(23,p23),(28,p28),(56,p56)]
def horizontal : HLabel → Parameters → P
  | .h17 => h17
  | .h18 => h18
  | .h22 => h22
  | .h23 => h23
  | .h24 => h24
  | .h25 => h25
  | .h28 => h28
  | .h29 => h29
  | .h30 => h30
  | .h31 => h31
  | .h35 => h35
  | .h36 => h36
  | .h37 => h37
  | .h38 => h38
  | .h39 => h39
  | .h40 => h40
  | .h41 => h41
  | .h42 => h42
  | .h43 => h43
  | .h44 => h44
  | .h46 => h46
def tilted : TLabel → Parameters → P
  | .t32 => t32
  | .t45 => t45
  | .t47 => t47
  | .t48 => t48
  | .t49 => t49
  | .t52 => t52
  | .t53 => t53
  | .t54 => t54
  | .t55 => t55
  | .t56 => t56
  | .t57 => t57
end Book06.Quartic

namespace Book06.Quartic
open Set Metric Polynomial MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open Ch6Upper Ch6Upper.Plane56.ThinError
/-! The coordinates are 5 through 54 followed by 3, with 4 as the
free height. Take the supremum of the tilted distance along the vertical line. -/
def projectBase (p : P) : Base := WithLp.toLp 2 fun i : Fin 51 =>
    if i.val = 50 then p.coeff 3 else p.coeff (i.val + 5)
def project (p : P) : Full := pair (projectBase p) (p.coeff 4)
def normalized (p : P) : Prop := p.coeff 56 = 1 ∧ p.coeff 55 = 0
def rawHorizontal : Set Full :=
    {z | ∃ (l : HLabel) (v : Parameters), normalized (horizontal l v) ∧ project (horizontal l v) = z}
def horizontalBases : Set Base := WithLp.fst '' rawHorizontal
def rawTilted : Set Full :=
    {z | ∃ (l : TLabel) (v : Parameters), normalized (tilted l v) ∧ project (tilted l v) = z}
def eL56 (x : Base) : ℝ := ⨆ a : ℝ, infDist (pair x a) (closure rawTilted)
def eH56 (x : Base) : ℝ := infDist x (closure horizontalBases)
def jointValue : ℝ := sSup ((fun y => min (eH56 y) (eL56 y)) '' unitBox56)

open MF25.ChapterSix.UpperComplete
def jointBoundary56 : Set Full := closure (rawHorizontal ∪ rawTilted)
abbrev Pt := ℝ × ℝ
abbrev Upper := Fin 50 → ℝ
def baseAt (h : Upper) (b : ℝ) : Base := WithLp.toLp 2 fun i : Fin 51 =>
  if hi : i.val < 50 then h ⟨i.val,hi⟩ else b
def atPlane (h : Upper) (p : Pt) : Full := pair (baseAt h p.2) p.1
def tiltSlice (h : Upper) : Set Pt := atPlane h ⁻¹' closure rawTilted
def horizSlice (h : Upper) : Set ℝ := baseAt h ⁻¹' closure horizontalBases
def chamber (h : Upper) (p : Pt) := connectedComponentIn (tiltSlice h)ᶜ p
def projection (h : Upper) (p : Pt) := Prod.snd '' chamber h p
def vacancy (h : Upper) (b : ℝ) := connectedComponentIn (horizSlice h)ᶜ b
def overlap (h : Upper) (p : Pt) (b : ℝ) := projection h p ∩ vacancy h b


/-- Check the compressed programs against all 21 published horizontal outputs. -/
theorem horizontal_eq : horizontal = horizontalOutput := by
  funext l v
  cases l <;> rfl

/-- Check the compressed programs against all 11 published tilted outputs. -/
theorem tilted_eq : tilted = tiltedOutput := by
  funext l v
  cases l <;> rfl

theorem horizontal_error_eq : eH56 = MF25.ChapterSix.HistoryJets.eH56 := by
  unfold eH56 horizontalBases rawHorizontal
  rw [horizontal_eq]
  rfl

theorem tilted_error_eq : eL56 = MF25.ChapterSix.HistoryJets.eL56 := by
  unfold eL56 rawTilted
  rw [tilted_eq]
  rfl

theorem maximum_eq : jointValue = Ch6Upper.Plane56.ThinError.jointValue := by
  unfold jointValue
  rw [horizontal_error_eq, tilted_error_eq]
  rfl

theorem raw_horizontal_eq : rawHorizontal = MF25.ChapterSix.HistoryJets.rawHorizontal := by
  unfold rawHorizontal
  rw [horizontal_eq]
  rfl

theorem raw_tilted_eq : rawTilted = MF25.ChapterSix.HistoryJets.rawTilted := by
  unfold rawTilted
  rw [tilted_eq]
  rfl

theorem union_eq : jointBoundary56 = MF25.ChapterSix.HistoryJets.jointBoundary56 := by
  unfold jointBoundary56
  rw [raw_horizontal_eq, raw_tilted_eq]
  rfl

theorem interval_eq : overlap = Ch6Upper.Plane56.Intervals.overlap := by
  unfold overlap projection chamber vacancy tiltSlice horizSlice horizontalBases
  rw [raw_horizontal_eq, raw_tilted_eq]
  rfl

theorem eL56_bounded (x : Base) :
    BddAbove (range (fun a : ℝ => infDist (pair x a) (closure rawTilted))) := by
  rw [raw_tilted_eq]
  exact MF25.ChapterSix.HistoryJets.eL56_bounded x

theorem eH56_lipschitz : LipschitzWith 1 eH56 := by
  rw [horizontal_error_eq]
  exact MF25.ChapterSix.HistoryJets.eH56_lipschitz

theorem eL56_lipschitz : LipschitzWith 1 eL56 := by
  rw [tilted_error_eq]
  exact MF25.ChapterSix.HistoryJets.eL56_lipschitz

theorem normalized_degree56_error (x : Base) :
    (⨆ a : ℝ, infDist (pair x a) jointBoundary56) =
    min (eH56 x) (eL56 x) := by
  rw [union_eq, horizontal_error_eq, tilted_error_eq]
  exact MF25.ChapterSix.HistoryJets.normalized_degree56_error x

theorem actual_J56_attained :
    ∃ x ∈ unitBox56, IsGreatest ((fun z=>min (eH56 z) (eL56 z)) '' unitBox56)
       (⨆ a : ℝ, infDist (pair x a) jointBoundary56) := by
  rw [union_eq, horizontal_error_eq, tilted_error_eq]
  exact MF25.ChapterSix.HistoryJets.actual_J56_attained

theorem joint_max :
    IsGreatest ((fun y => min (eH56 y) (eL56 y)) '' unitBox56) jointValue := by
  rw [maximum_eq, horizontal_error_eq, tilted_error_eq]
  exact Ch6Upper.Plane56.ThinError.joint_max

theorem comparison_with_entire_image :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      c * allError^(53/2:ℝ) ≤ jointValue ∧ jointValue ≤ C * allError := by
  rw [maximum_eq]
  exact Ch6Upper.Plane56.ThinError.comparison_with_entire_image

theorem reduced_gap : 0 < jointValue ↔ (TypicalCost.H 8 56).Nonempty := by
  rw [maximum_eq]
  exact Ch6Upper.Plane56.ThinError.reduced_gap

theorem original_density_iff : Dense full56 ↔ jointBoundary56 = univ := by
  rw [union_eq]
  exact Ch6Upper.Plane56.Intervals.original_density_iff

theorem target_gap (x : TypicalCost.Targets 56) :
    x ∈ TypicalCost.H 8 56 ↔ x.val ∉ closure full56 := by
  exact Ch6Upper.Plane56.Intervals.target_gap x

theorem degree56_gap_iff_overlap :
    (TypicalCost.H 8 56).Nonempty ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by
  rw [interval_eq]
  exact Ch6Upper.Plane56.Intervals.degree56_gap_iff_overlap

theorem positive_error_iff_overlap : 0 < allError ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by
  rw [interval_eq]
  exact Ch6Upper.Plane56.Intervals.positive_error_iff_overlap

theorem degree56_typical_iff : 8 < TypicalCost.tau 56 (by decide) ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by
  rw [interval_eq]
  exact Ch6Upper.Plane56.Intervals.degree56_typical_iff

end Book06.Quartic
end

#print axioms Ch6Upper.Seven42.universal_seven_42
#print axioms Ch6Upper.Eight55.universal_eight_55
#print axioms Ch6Upper.TypicalCost.target_horner
#print axioms Ch6Upper.TypicalCost.cost_le_iff
#print axioms Ch6Upper.TypicalCost.cost_regular_dense
#print axioms Ch6Upper.TypicalCost.published_typical_endpoints
#print axioms Ch6Upper.TypicalCost.dense_iff_ambient
#print axioms Ch6Upper.TypicalCost.tau_le_iff_actual_dense
#print axioms Ch6Upper.TypicalCost.positive_dense_max
#print axioms Book06.CubicLine.FreeRows.cubic6_two_tails
#print axioms Book06.CubicLine.FreeRows.cubic7_two_tails
#print axioms Book06.CubicLine.FreeRows.cubic8_two_tails
#print axioms MF25.LocalConvexity.Circuits.actual_boundaries
#print axioms MF25.LocalConvexity.Circuits.actual_degrees
#print axioms MF25.LocalConvexity.Circuits.first_actual
#print axioms MF25.LocalConvexity.Circuits.second_actual
#print axioms MF25.LocalConvexity.Circuits.simultaneous_actual
#print axioms MF25.LocalConvexity.Circuits.triples_actual
#print axioms MF25.LocalConvexity.Circuits.density_windows
#print axioms MF25.SevenFlag.guarded_subset
#print axioms MF25.SevenFlag.degree44_density_iff
#print axioms MF25.SevenFlag.degree44_no_gap_iff
#print axioms MF25.SevenFlag.guarded_rational_control
#print axioms Book06.Quartic.eL56_bounded
#print axioms Book06.Quartic.eH56_lipschitz
#print axioms Book06.Quartic.eL56_lipschitz
#print axioms Book06.Quartic.normalized_degree56_error
#print axioms Book06.Quartic.actual_J56_attained
#print axioms Book06.Quartic.joint_max
#print axioms Book06.Quartic.comparison_with_entire_image
#print axioms Book06.Quartic.reduced_gap
#print axioms Book06.Quartic.original_density_iff
#print axioms Book06.Quartic.target_gap
#print axioms Book06.Quartic.degree56_gap_iff_overlap
#print axioms Book06.Quartic.positive_error_iff_overlap
#print axioms Book06.Quartic.degree56_typical_iff
