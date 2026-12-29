module

public import RankCompetition.TR05.JetRank
public import RankCompetition.TR05.JetMove

/-!
Splitting one positive block into two positive blocks preserves total length.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial
variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
  {b : I → ℕ} {i : I} {a c : ℕ}

abbrev Added (i : I) := Option (Option {j : I // j ≠ i})

def divided (b : I → ℕ) (i : I) (a c : ℕ) : Added i → ℕ
  | none => a+1
  | some none => c+1
  | some (some j) => b j

omit [Fintype I] in
theorem divided_pos (hb : ∀ i, 0 < b i) : ∀ j, 0 < divided b i a c j
  | none => Nat.succ_pos _
  | some none => Nat.succ_pos _
  | some (some j) => hb j

theorem divided_sum (h : b i = a+1+(c+1)) :
    ∑ j, divided b i a c j = ∑ j, b j := by
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_eq_add_sum_subtype_ne b i,h]
  simp [divided,add_assoc]

theorem added_card (i : I) : Fintype.card (Added i) = Fintype.card I + 1 := by
  have he := Fintype.card_congr (Equiv.optionSubtypeNe i)
  rw [Fintype.card_option,he]

def move (e : K) (b : I → ℕ) (i : I) (a c : ℕ) (U W : ℝ[X]) (v : ℝ)
    (y : ℝ × Data b K) : Data (divided b i a c) K
  | none => moveData e (a+1) U v (y.1^(a+1+c))⁻¹ y.1 (y.2 i)
  | some none => moveData e (c+1) W (-1) (y.1^(a+1+c))⁻¹ y.1 (y.2 i)
  | some (some j) => y.2 j

theorem move_smooth (e : K) (b : I → ℕ) (i : I) (a c : ℕ) (U W : ℝ[X]) (v : ℝ)
    (y : ℝ × Data b K) (hy : y.1 ≠ 0) :
    DifferentiableAt ℝ (move e b i a c U W v) y := by
  have hi : DifferentiableAt ℝ (fun x : ℝ × Data b K => (x.1^(a+1+c))⁻¹) y :=
    (differentiableAt_fst.pow _).inv (pow_ne_zero _ hy)
  have hj (j : I) : DifferentiableAt ℝ (fun x : ℝ × Data b K => x.2 j) y :=
    differentiableAt_pi.mp differentiableAt_snd j
  apply differentiableAt_pi.mpr
  rintro (_|(_|j))
  · exact move_differentiable e (a+1) U v hi differentiableAt_fst (hj i)
  · exact move_differentiable e (c+1) W (-1) hi differentiableAt_fst (hj i)
  · exact hj j

end RankCompetition.TR05.Jet
