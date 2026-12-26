module

public import MAISO45OptimalDictionaries
public import MAISRealQuantifierElimination

@[expose] public section

/-! # O45 recovery from attainable and Hall-obstructed gain sets -/

open MAIS.O45 MAIS.O45OptimalDictionaries MAIS.RealQuantifierElimination
open MAIS.PolynomialBranches MvPolynomial SignType

namespace MAIS.O45RecoveryDecision

/-- The physical gains attained by dictionaries of distinct unit directions. -/
def gains (d : ℕ) (S τ : ℝ) : Set ℝ :=
  { z | ∃ D : Fin d → Plane, (∀ i, unit (D i)) ∧ Function.Injective D ∧ populationGain S τ D = z }

/-- Attained gains with Hall obstructions, with eligibility at equality. -/
def obstructedGains (d : ℕ) (S τ ε : ℝ) : Set ℝ :=
  { z | ∃ D : Fin d → Plane, (∀ i, unit (D i)) ∧ Function.Injective D ∧ populationGain S τ D = z ∧
    ∃ T : Finset (Fin 4), T.Nonempty ∧ (T.biUnion (eligible ε D)).card < T.card }

def AllOptimizersRecover (d : ℕ) (S τ ε : ℝ) : Prop :=
  ∀ D : Fin d → Plane, admissible D →
    (∀ E : Fin d → Plane, admissible E → populationGain S τ E ≤ populationGain S τ D) →
    recovers ε D

private theorem admissible_of_unit {d : ℕ} {D : Fin d → Plane}
    (hD : ∀ i, unit (D i)) : admissible D := fun i => le_of_eq (hD i)

theorem recovery_iff_greatest_and_no_obstruction {d : ℕ} {S τ ε : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2) :
    AllOptimizersRecover d S τ ε ↔
      ∃ z, IsGreatest (gains d S τ) z ∧ z ∉ obstructedGains d S τ ε := by
  obtain ⟨D, hD, hinj, hmax⟩ := populationGain_attains_distinct_unit (ι := Fin d) hS hS' hτ hτ'
  let z := populationGain S τ D
  have hgreat : IsGreatest (gains d S τ) z := by
    refine ⟨⟨D, hD, hinj, rfl⟩, ?_⟩
    rintro v ⟨E, hE, _, rfl⟩
    exact hmax E (admissible_of_unit hE)
  constructor
  · refine fun h => ⟨z, hgreat, ?_⟩
    rintro ⟨E, hE, _, hev, hbad⟩
    have hEMax (F : Fin d → Plane) (hF : admissible F) :
        populationGain S τ F ≤ populationGain S τ E := by
      calc
        populationGain S τ F ≤ z := hmax F hF
        _ = populationGain S τ E := hev.symm
    exact ((not_recovers_iff_hall ε E).mpr hbad) (h E (admissible_of_unit hE) hEMax)
  · intro h E hE hEMax
    obtain ⟨v, hv, hgood⟩ := h
    have hval : populationGain S τ E = v :=
      (le_antisymm (hmax E hE) (hEMax D (admissible_of_unit hD))).trans (hgreat.unique hv)
    by_contra hbad
    obtain ⟨hu, hi⟩ := optimalDictionary_distinct_unit hS hS' hτ hτ' E hE hEMax
    exact hgood ⟨E, hu, hi, hval, (not_recovers_iff_hall ε E).mp hbad⟩

/-- The outer comparison in the O45 recovery test. The formulas supplied
for the two lists each use one free coordinate for their queried gain. -/
noncomputable def recoveryFormula {ι : Type*} (A B : Formula (Option ι)) : Formula ι :=
  .exists_ (.and A (.and (.not (.exists_
    (.and (A.rename fun j => j.elim none (fun i => some (some i)))
      (.atom (X none - X (some none)) 1)))) (.not B)))

theorem recoveryFormula_iff {ι : Type*} (A B : Formula (Option ι)) (p : ι → ℝ)
    (G H : Set ℝ)
    (hA : ∀ z, A.Holds (fun i => i.elim z p) ↔ z ∈ G)
    (hB : ∀ z, B.Holds (fun i => i.elim z p) ↔ z ∈ H) :
    (recoveryFormula A B).Holds p ↔ ∃ z, IsGreatest G z ∧ z ∉ H := by
  classical
  simp only [recoveryFormula, Formula.Holds, Formula.holds_rename, map_sub, aeval_X,
    sign_eq_one_iff, sub_pos, Option.elim_none, Option.elim_some]
  have hre (z w : ℝ) :
      (fun j : Option (Option ι) => j.elim w (fun i => i.elim z p)) ∘
          (fun j : Option ι => j.elim none (fun i => some (some i))) =
        fun i => i.elim w p := by
    funext i
    cases i <;> rfl
  simp_rw [hre, hA, hB, not_exists, not_and, not_lt]
  exact ⟨fun ⟨z, hz, hmax, hgood⟩ => ⟨z, ⟨hz, hmax⟩, hgood⟩,
    fun ⟨z, ⟨hz, hmax⟩, hgood⟩ => ⟨z, hz, hmax, hgood⟩⟩

/-- Once the two exact gain predicates are supplied, the polynomial sign
compiler implements the recovery test for the original population problem. -/
theorem recovery_eliminate_correct {ι : Type*} {d : ℕ} {S τ ε : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2)
    (A B : Formula (Option ι)) (p : ι → ℝ)
    (hA : ∀ z, A.Holds (fun i => i.elim z p) ↔ z ∈ gains d S τ)
    (hB : ∀ z, B.Holds (fun i => i.elim z p) ↔ z ∈ obstructedGains d S τ ε) :
    (recoveryFormula A B).eliminate.run p = true ↔ AllOptimizersRecover d S τ ε :=
  (Formula.eliminate_correct _ _).trans
    ((recoveryFormula_iff A B p _ _ hA hB).trans
      (recovery_iff_greatest_and_no_obstruction hS hS' hτ hτ').symm)

section DictionaryFormulas

noncomputable section

/-- The original sparsity, coding penalty and cosine tolerance, in order. -/
abbrev Parameters := Fin 3

/-- Free coordinates for both rows of a dictionary and the four real
parameters, including the gain in the first option coordinate. -/
abbrev DictionaryVariables (d : ℕ) := Fin d ⊕ (Fin d ⊕ Option Parameters)

def recoveryParameters (S τ ε : ℝ) : Parameters → ℝ := ![S, τ, ε]

def dictionaryAssignment {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) :
    DictionaryVariables d → ℝ :=
  Sum.elim (fun i => (D i).1) (Sum.elim (fun i => (D i).2) (fun i => i.elim z (recoveryParameters S τ ε)))

abbrev ParameterPolynomial (d : ℕ) := MvPolynomial (DictionaryVariables d) ℚ

def coordX {d : ℕ} (i : Fin d) : ParameterPolynomial d := X (.inl i)
def coordY {d : ℕ} (i : Fin d) : ParameterPolynomial d := X (.inr (.inl i))

def unitFormula {d : ℕ} (i : Fin d) : Formula (DictionaryVariables d) :=
  .atom (coordX i ^ 2 + coordY i ^ 2 - 1) 0

private theorem holds_unitFormula {d : ℕ} (i : Fin d) (D : Fin d → Plane) (S τ ε z : ℝ) :
    (unitFormula i).Holds (dictionaryAssignment D S τ ε z) ↔ unit (D i) := by
  simp [unitFormula, Formula.Holds, coordX, coordY, dictionaryAssignment, unit, dot, pow_two, sub_eq_zero]

def separateFormula {d : ℕ} (i j : Fin d) : Formula (DictionaryVariables d) :=
  if i = j then .constant true
  else .not (.and (.atom (coordX i - coordX j) 0) (.atom (coordY i - coordY j) 0))

private theorem holds_separateFormula {d : ℕ} (i j : Fin d) (D : Fin d → Plane) (S τ ε z : ℝ) :
    (separateFormula i j).Holds (dictionaryAssignment D S τ ε z) ↔ (D i = D j → i = j) := by
  by_cases h : i = j
  · simp [separateFormula, Formula.Holds, h]
  · simp [separateFormula, Formula.Holds, h, coordX, coordY, dictionaryAssignment, Prod.ext_iff, sub_eq_zero]

def dictionaryFormula (d : ℕ) : Formula (DictionaryVariables d) :=
  .and (.allFinite unitFormula) (.allFinite fun i => .allFinite fun j => separateFormula i j)

private theorem holds_dictionaryFormula {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) :
    (dictionaryFormula d).Holds (dictionaryAssignment D S τ ε z) ↔
      (∀ i, unit (D i)) ∧ Function.Injective D := by
  simp [dictionaryFormula, Formula.Holds, holds_unitFormula, holds_separateFormula, Function.Injective]

def axisProjection {d : ℕ} (e : Fin 4) (i : Fin d) : ParameterPolynomial d :=
  ![coordX i, -coordX i, coordY i, -coordY i] e

private theorem eval_axisProjection {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) (e : Fin 4) (i : Fin d) :
    aeval (dictionaryAssignment D S τ ε z) (axisProjection e i) = dot (signedAxes e) (D i) := by
  fin_cases e <;> simp [axisProjection, coordX, coordY, dictionaryAssignment, signedAxes, dot]

def edgeFormula {d : ℕ} (e : Fin 4) (i : Fin d) : Formula (DictionaryVariables d) :=
  .not (.atom (axisProjection e i - (1 - X (.inr (.inr (some 2))))) (-1))

private theorem holds_edgeFormula {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) (e : Fin 4) (i : Fin d) :
    (edgeFormula e i).Holds (dictionaryAssignment D S τ ε z) ↔ 1 - ε ≤ dot (signedAxes e) (D i) := by
  have hε : dictionaryAssignment D S τ ε z (.inr (.inr (some 2))) = ε := rfl
  simp only [edgeFormula, Formula.Holds, map_sub, aeval_X, map_one, eval_axisProjection, hε,
    sign_eq_neg_one_iff, not_lt, sub_nonneg]

def matchingFormula (d : ℕ) : Formula (DictionaryVariables d) :=
  .anyFinite fun f : Fin 4 → Fin d =>
    if Function.Injective f then .allFinite fun e => edgeFormula e (f e) else .constant false

private theorem holds_matchingFormula {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) :
    (matchingFormula d).Holds (dictionaryAssignment D S τ ε z) ↔ recovers ε D := by
  simp only [matchingFormula, Formula.holds_anyFinite, recovers]
  apply exists_congr
  intro f
  split_ifs with h <;> simp [h, Formula.Holds, holds_edgeFormula]

/-- The attainable gain predicate, supplied with a formula for population
gain on dictionaries of distinct unit atoms. -/
def attainableFormula {d : ℕ} (graph : Formula (DictionaryVariables d)) : Formula (Option Parameters) :=
  .existsFin (.existsFin (.and (dictionaryFormula d) graph))

/-- The obstructed gain predicate uses the same graph and keeps only the
dictionaries without a recovery matching. -/
def obstructedFormula {d : ℕ} (graph : Formula (DictionaryVariables d)) : Formula (Option Parameters) :=
  attainableFormula (.and graph (.not (matchingFormula d)))

theorem attainableFormula_correct {d : ℕ} (graph : Formula (DictionaryVariables d))
    (S τ ε z : ℝ)
    (hg : ∀ D : Fin d → Plane, (∀ i, unit (D i)) → Function.Injective D →
      (graph.Holds (dictionaryAssignment D S τ ε z) ↔ populationGain S τ D = z)) :
    (attainableFormula graph).Holds (fun i => i.elim z (recoveryParameters S τ ε)) ↔ z ∈ gains d S τ := by
  simp only [attainableFormula, Formula.holds_existsFin, Formula.Holds, gains, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, u, hu, hgraph⟩
    let D : Fin d → Plane := fun i => (u i, v i)
    have hd := (holds_dictionaryFormula D S τ ε z).mp hu
    exact ⟨D, hd.1, hd.2, (hg D hd.1 hd.2).mp hgraph⟩
  · rintro ⟨D, hunit, hinj, hgain⟩
    exact ⟨fun i => (D i).2, fun i => (D i).1, (holds_dictionaryFormula D S τ ε z).mpr ⟨hunit, hinj⟩,
      (hg D hunit hinj).mpr hgain⟩

theorem obstructedFormula_correct {d : ℕ} (graph : Formula (DictionaryVariables d))
    (S τ ε z : ℝ)
    (hg : ∀ D : Fin d → Plane, (∀ i, unit (D i)) → Function.Injective D →
      (graph.Holds (dictionaryAssignment D S τ ε z) ↔ populationGain S τ D = z)) :
    (obstructedFormula graph).Holds (fun i => i.elim z (recoveryParameters S τ ε)) ↔
      z ∈ obstructedGains d S τ ε := by
  simp only [obstructedFormula, attainableFormula, Formula.holds_existsFin, Formula.Holds,
    obstructedGains, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, u, hu, hgraph, hmatch⟩
    let D : Fin d → Plane := fun i => (u i, v i)
    have hd := (holds_dictionaryFormula D S τ ε z).mp hu
    exact ⟨D, hd.1, hd.2, (hg D hd.1 hd.2).mp hgraph,
      (not_recovers_iff_hall ε D).mp (fun h => hmatch ((holds_matchingFormula D S τ ε z).mpr h))⟩
  · rintro ⟨D, hunit, hinj, hgain, hhall⟩
    exact ⟨fun i => (D i).2, fun i => (D i).1, (holds_dictionaryFormula D S τ ε z).mpr ⟨hunit, hinj⟩,
      (hg D hunit hinj).mpr hgain, fun h => (not_recovers_iff_hall ε D).mpr hhall
        ((holds_matchingFormula D S τ ε z).mp h)⟩

/-- The fixed-width recovery decision, with only the graph of physical
gain on distinct unit dictionaries supplied as an input formula. -/
theorem dictionaryRecovery_eliminate_correct {d : ℕ} {S τ ε : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2)
    (graph : Formula (DictionaryVariables d))
    (hg : ∀ z (D : Fin d → Plane), (∀ i, unit (D i)) → Function.Injective D →
      (graph.Holds (dictionaryAssignment D S τ ε z) ↔ populationGain S τ D = z)) :
    (recoveryFormula (attainableFormula graph) (obstructedFormula graph)).eliminate.run
      (recoveryParameters S τ ε) = true ↔ AllOptimizersRecover d S τ ε :=
  recovery_eliminate_correct hS hS' hτ hτ' _ _ _
    (fun z => attainableFormula_correct graph S τ ε z (hg z))
    (fun z => obstructedFormula_correct graph S τ ε z (hg z))

/-- Turn finite rational arithmetic for the gain into a polynomial graph. -/
def gainGraph {d : ℕ} (tree : SignTree (DictionaryVariables d) (Expr (DictionaryVariables d))) :
    Formula (DictionaryVariables d) :=
  .ofSignTree (tree.bind fun value =>
    ((value - .polynomial (X (.inr (.inr none)))).signTree).bind fun s =>
      .leaf (s == 0))

theorem holds_gainGraph {d : ℕ} (tree : SignTree (DictionaryVariables d) (Expr (DictionaryVariables d)))
    (D : Fin d → Plane) (S τ ε z : ℝ) :
    (gainGraph tree).Holds (dictionaryAssignment D S τ ε z) ↔
      (tree.run (dictionaryAssignment D S τ ε z)).eval (dictionaryAssignment D S τ ε z) = z := by
  have hz : dictionaryAssignment D S τ ε z (.inr (.inr none)) = z := rfl
  simp only [gainGraph, Formula.holds_ofSignTree, SignTree.run_bind, SignTree.run_leaf,
    Expr.run_signTree, Expr.eval_sub, beq_iff_eq, sign_eq_zero_iff, sub_eq_zero]
  have he : Expr.eval (dictionaryAssignment D S τ ε z) (.polynomial (X (.inr (.inr none)))) = z := by
    change aeval (dictionaryAssignment D S τ ε z) (X (.inr (.inr none))) = z
    rw [aeval_X]
    exact hz
  rw [he]

/-- The polynomial test rejects at and above the gain cutoff. -/
def dictionaryRecoveryFormula {d : ℕ} (graph : Formula (DictionaryVariables d)) : Formula Parameters :=
  .and (.atom (2 - X 1 ^ 2) 1) (recoveryFormula (attainableFormula graph) (obstructedFormula graph))

/-- For positive coding penalty and the paper's tolerance range, the test
is equivalent to recovery by every physical population optimizer. The
only supplied formula is the subcritical graph of the physical gain. -/
theorem dictionaryRecoveryFormula_correct {d : ℕ} {S τ ε : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hτ : 0 < τ) (hε : ε < 1)
    (graph : Formula (DictionaryVariables d))
    (hg : τ < Real.sqrt 2 → ∀ z (D : Fin d → Plane), (∀ i, unit (D i)) → Function.Injective D →
      (graph.Holds (dictionaryAssignment D S τ ε z) ↔ populationGain S τ D = z)) :
    (dictionaryRecoveryFormula graph).eliminate.run (recoveryParameters S τ ε) = true ↔
      AllOptimizersRecover d S τ ε := by
  rw [Formula.eliminate_correct]
  have ht : (recoveryParameters S τ ε) 1 = τ := rfl
  have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  change (sign (aeval (recoveryParameters S τ ε) (2 - X 1 ^ 2)) = 1 ∧ _) ↔ _
  simp only [map_sub, map_ofNat, map_pow, aeval_X, ht, sign_eq_one_iff, sub_pos]
  have hguard : τ ^ 2 < 2 ↔ τ < Real.sqrt 2 := by
    simpa only [hsq] using (sq_lt_sq₀ hτ.le hr)
  rw [hguard]
  by_cases hc : τ < Real.sqrt 2
  · rw [and_iff_right hc, ← Formula.eliminate_correct]
    exact dictionaryRecovery_eliminate_correct hS hS' hτ hc graph (hg hc)
  · have noRecovery : ¬ AllOptimizersRecover d S τ ε := by
      obtain ⟨hD, hmax, hbad⟩ :=
        largePenalty_nonrecovering_optimum (ι := Fin d) (s := S) (not_lt.mp hc) hε
      exact fun h => hbad (h (fun _ => 0) hD hmax)
    simp [hc, noRecovery]

end

end DictionaryFormulas

end MAIS.O45RecoveryDecision

#print axioms MAIS.O45RecoveryDecision.recovery_iff_greatest_and_no_obstruction
#print axioms MAIS.O45RecoveryDecision.recovery_eliminate_correct
#print axioms MAIS.O45RecoveryDecision.dictionaryRecovery_eliminate_correct

#print axioms MAIS.O45RecoveryDecision.holds_gainGraph
#print axioms MAIS.O45RecoveryDecision.dictionaryRecoveryFormula_correct
