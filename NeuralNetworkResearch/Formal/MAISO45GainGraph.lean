import MAISO45AreaKernel
import MAISO45RecoveryDecision

/-! # Assembling the evaluated kernel graph at fixed width -/

open MAIS.O45 MAIS.O45CyclicCover MAIS.O45AreaKernel
open MAIS.O45RecoveryDecision MAIS.RealQuantifierElimination
open MAIS.PolynomialBranches MAIS.O45StripArithmetic MvPolynomial SignType

namespace MAIS.O45GainGraph

noncomputable section

private def dirX {d : ℕ} (i : Fin d) : MvPolynomial (DictionaryVariables d) ℚ := X (.inl i)
private def dirY {d : ℕ} (i : Fin d) : MvPolynomial (DictionaryVariables d) ℚ := X (.inr (.inl i))

private def crossPolynomial {d : ℕ} (u v : Fin d) : MvPolynomial (DictionaryVariables d) ℚ :=
  dirX u * dirY v - dirY u * dirX v

private theorem eval_crossPolynomial {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) (u v : Fin d) :
    aeval (dictionaryAssignment D S τ ε z) (crossPolynomial u v) = cross (D u) (D v) := by
  simp [crossPolynomial, dirX, dirY, dictionaryAssignment, cross, mul_comm]

private def weakPositive {ι : Type*} (p : MvPolynomial ι ℚ) : Formula ι := .not (.atom p (-1))
private def weakNegative {ι : Type*} (p : MvPolynomial ι ℚ) : Formula ι := .not (.atom p 1)

private theorem holds_weakPositive {ι : Type*} (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    (weakPositive p).Holds x ↔ 0 ≤ aeval x p := sign_eq_neg_one_iff.not.trans not_lt

private theorem holds_weakNegative {ι : Type*} (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    (weakNegative p).Holds x ↔ aeval x p ≤ 0 := sign_eq_one_iff.not.trans not_lt

private def either {ι : Type*} (a b : Formula ι) : Formula ι := .not (.and (.not a) (.not b))

private theorem holds_either {ι : Type*} (a b : Formula ι) (x : ι → ℝ) :
    (either a b).Holds x ↔ a.Holds x ∨ b.Holds x := by
  classical
  change ¬(¬a.Holds x ∧ ¬b.Holds x) ↔ _
  tauto

private def outsideFormula {d : ℕ} (u v w : Fin d) : Formula (DictionaryVariables d) :=
  let short := weakPositive (crossPolynomial u v)
  let a := weakNegative (crossPolynomial u w)
  let b := weakNegative (crossPolynomial w v)
  either (.and short (either a b)) (.and (.not short) (.and a b))

private theorem holds_outsideFormula {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) (u v w : Fin d) :
    (outsideFormula u v w).Holds (dictionaryAssignment D S τ ε z) ↔ outsideSector (D u) (D v) (D w) := by
  simp only [outsideFormula, holds_either, Formula.Holds, holds_weakPositive, holds_weakNegative,
    eval_crossPolynomial, outsideSector]
  split_ifs <;> simp [*]

/-- The cover is stated separately so the graph proof can use any valid
cyclic successor. -/
def IsCyclicCover {d : ℕ} (D : Fin d → Plane) (next : Fin d → Fin d) : Prop :=
  (∀ i, i ≠ next i) ∧
  (∀ i j, outsideSector (D i) (D (next i)) (D j)) ∧
  (∀ h, ∃ i, inSector (D i) (D (next i)) h)

theorem exists_isCyclicCover {d : ℕ} (hd : 2 ≤ d) (D : Fin d → Plane)
    (hunit : ∀ i, unit (D i)) (hinj : Function.Injective D) :
    ∃ next : Fin d → Fin d, IsCyclicCover D next := by
  obtain ⟨next, hdist, hsector, hcover⟩ :=
    finite_unit_dictionary_cyclic_cover D hunit hinj (by simpa using hd)
  exact ⟨next, fun i e => hdist i (congrArg D e), hsector, hcover⟩

/-- No algebraic graph is required for the choice of angle used by the
existence proof. Any covering successor gives the same physical sum. -/
theorem sum_of_cyclicCover_eq_gain {d : ℕ} {S τ : ℝ} (hτ : 0 < τ) (D : Fin d → Plane)
    (hunit : ∀ i, unit (D i)) (hinj : Function.Injective D) (next : Fin d → Fin d)
    (hnext : IsCyclicCover D next) :
    (∑ i, evaluatedKernel S τ D next i) = populationGain S τ D :=
  (populationGain_eq_sum_evaluatedKernels hτ D hunit next
    (fun i e => hnext.1 i (hinj e)) hnext.2.1 hnext.2.2).symm

private abbrev WithPoint (d : ℕ) := Option (Option (DictionaryVariables d))
private abbrev PointPolynomial (d : ℕ) := MvPolynomial (WithPoint d) ℚ

private def pointAssignment {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) (h : Plane) :
    WithPoint d → ℝ :=
  fun j => j.elim h.2 (fun k => k.elim h.1 (dictionaryAssignment D S τ ε z))

private def liftedPolynomial {d : ℕ} (p : MvPolynomial (DictionaryVariables d) ℚ) :
    PointPolynomial d := rename (fun i => some (some i)) p

private theorem eval_liftedPolynomial {d : ℕ} (p : MvPolynomial (DictionaryVariables d) ℚ)
    (D : Fin d → Plane) (S τ ε z : ℝ) (h : Plane) :
    aeval (pointAssignment D S τ ε z h) (liftedPolynomial p) =
      aeval (dictionaryAssignment D S τ ε z) p := by
  rw [liftedPolynomial, aeval_rename]
  rfl

private def pointCross {d : ℕ} (u : Fin d) : PointPolynomial d :=
  liftedPolynomial (dirX u) * X none - liftedPolynomial (dirY u) * X (some none)

private theorem eval_pointCross {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) (h : Plane) (u : Fin d) :
    aeval (pointAssignment D S τ ε z h) (pointCross u) = cross (D u) h := by
  rw [pointCross, map_sub, map_mul, map_mul, aeval_X, aeval_X, eval_liftedPolynomial, eval_liftedPolynomial]
  simp [dirX, dirY, dictionaryAssignment, pointAssignment, cross]

private def insideFormula {d : ℕ} (u v : Fin d) : Formula (WithPoint d) :=
  let short := weakPositive (liftedPolynomial (crossPolynomial u v))
  let a := weakPositive (pointCross u)
  let b := weakNegative (pointCross v)
  either (.and short (.and a b)) (.and (.not short) (either a b))

private theorem holds_insideFormula {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ) (h : Plane) (u v : Fin d) :
    (insideFormula u v).Holds (pointAssignment D S τ ε z h) ↔ inSector (D u) (D v) h := by
  have hflip : cross (D v) h ≤ 0 ↔ 0 ≤ cross h (D v) := by
    have he : cross h (D v) = -cross (D v) h := by unfold cross; ring
    rw [he, neg_nonneg]
  simp only [insideFormula, holds_either, Formula.Holds, holds_weakPositive, holds_weakNegative,
    eval_liftedPolynomial, eval_crossPolynomial, eval_pointCross, hflip, inSector]
  split_ifs <;> simp [*]

private def coverFormula {d : ℕ} (next : Fin d → Fin d) : Formula (DictionaryVariables d) :=
  .forall_ (.forall_ (.anyFinite fun i => insideFormula i (next i)))

private theorem holds_coverFormula {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ)
    (next : Fin d → Fin d) :
    (coverFormula next).Holds (dictionaryAssignment D S τ ε z) ↔
      ∀ h, ∃ i, inSector (D i) (D (next i)) h := by
  classical
  simp only [coverFormula, Formula.forall_, Formula.Holds, not_exists, not_not, Formula.holds_anyFinite]
  simp only [not_forall, not_not]
  change (∀ x y : ℝ, ∃ i, (insideFormula i (next i)).Holds (pointAssignment D S τ ε z (x, y))) ↔ _
  simp_rw [holds_insideFormula]
  exact ⟨fun h q => h q.1 q.2, fun h x y => h (x, y)⟩

private def cyclicCoverFormula {d : ℕ} (next : Fin d → Fin d) : Formula (DictionaryVariables d) :=
  .and (.allFinite fun i => .constant (decide (i ≠ next i)))
    (.and (.allFinite fun i => .allFinite fun j => outsideFormula i (next i) j) (coverFormula next))

private theorem holds_cyclicCoverFormula {d : ℕ} (D : Fin d → Plane) (S τ ε z : ℝ)
    (next : Fin d → Fin d) :
    (cyclicCoverFormula next).Holds (dictionaryAssignment D S τ ε z) ↔ IsCyclicCover D next := by
  simp only [cyclicCoverFormula, Formula.Holds, Formula.holds_allFinite, decide_eq_true_eq,
    holds_outsideFormula, holds_coverFormula, IsCyclicCover]

/-- Use any valid covering successor. The validity test uses polynomial
determinants, including the semicircle and all boundary rays. -/
def assembleGainGraph {d : ℕ} (sumGraph : (Fin d → Fin d) → Formula (DictionaryVariables d)) :
    Formula (DictionaryVariables d) :=
  .anyFinite fun next => .and (cyclicCoverFormula next) (sumGraph next)

theorem holds_assembleGainGraph {d : ℕ} {S τ ε z : ℝ} (hd : 2 ≤ d) (hτ : 0 < τ)
    (D : Fin d → Plane) (hunit : ∀ i, unit (D i)) (hinj : Function.Injective D)
    (sumGraph : (Fin d → Fin d) → Formula (DictionaryVariables d))
    (hsum : ∀ next, IsCyclicCover D next →
      ((sumGraph next).Holds (dictionaryAssignment D S τ ε z) ↔ (∑ i, evaluatedKernel S τ D next i) = z)) :
    (assembleGainGraph sumGraph).Holds (dictionaryAssignment D S τ ε z) ↔ populationGain S τ D = z := by
  simp only [assembleGainGraph, Formula.holds_anyFinite, Formula.Holds, holds_cyclicCoverFormula]
  constructor
  · rintro ⟨next, hn, heq⟩
    exact (sum_of_cyclicCover_eq_gain hτ D hunit hinj next hn).symm.trans ((hsum next hn).mp heq)
  · intro h
    obtain ⟨next, hn⟩ := exists_isCyclicCover hd D hunit hinj
    exact ⟨next, hn, (hsum next hn).mpr ((sum_of_cyclicCover_eq_gain hτ D hunit hinj next hn).trans h)⟩

private def symbolicDictionary (d : ℕ) (i : Fin d) : SymbolicPlane (DictionaryVariables d) :=
  (.polynomial (dirX i), .polynomial (dirY i))

private def symbolicSparsity (d : ℕ) : Expr (DictionaryVariables d) :=
  .polynomial (X (.inr (.inr (some 0))))

private def symbolicPenalty (d : ℕ) : Expr (DictionaryVariables d) :=
  .polynomial (X (.inr (.inr (some 1))))

private def sumKernelTree {d : ℕ} (next : Fin d → Fin d) : SignTree (DictionaryVariables d) (Expr (DictionaryVariables d)) :=
  (SignTree.sequenceFinite fun i =>
    evaluatedKernelTree (symbolicSparsity d) (symbolicPenalty d) (symbolicDictionary d) next i).bind fun values =>
    .leaf (sumList ((Finset.univ : Finset (Fin d)).toList.map values))

private theorem sumKernelTree_correct {d : ℕ} (next : Fin d → Fin d) (D : Fin d → Plane) (S τ ε z : ℝ) :
    let env := dictionaryAssignment D S τ ε z
    ((sumKernelTree next).run env).eval env = ∑ i, evaluatedKernel S τ D next i := by
  let env := dictionaryAssignment D S τ ε z
  have hs : (symbolicSparsity d).eval env = S := by
    simp [symbolicSparsity, Expr.eval, env, dictionaryAssignment, recoveryParameters]
  have ht : (symbolicPenalty d).eval env = τ := by
    simp [symbolicPenalty, Expr.eval, env, dictionaryAssignment, recoveryParameters]
  have hD : (specializePlane env ∘ symbolicDictionary d) = D := by
    funext i
    simp [symbolicDictionary, specializePlane, Expr.eval, env, dirX, dirY, dictionaryAssignment]
  change ((sumKernelTree next).run env).eval env = _
  simp only [sumKernelTree, SignTree.run_bind, SignTree.run_sequenceFinite, SignTree.run_leaf,
    eval_sumList, List.map_map]
  rw [Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply, evaluatedKernelTree_correct, hs, ht, hD]

/-- A polynomial formula for the complete gain graph of the original
physical dictionary. It uses the finite vertical-slicing route. -/
def dictionaryGainGraph (d : ℕ) : Formula (DictionaryVariables d) :=
  assembleGainGraph fun next => gainGraph (sumKernelTree next)

theorem dictionaryGainGraph_correct {d : ℕ} {S τ ε z : ℝ} (hd : 2 ≤ d) (hτ : 0 < τ)
    (D : Fin d → Plane) (hunit : ∀ i, unit (D i)) (hinj : Function.Injective D) :
    (dictionaryGainGraph d).Holds (dictionaryAssignment D S τ ε z) ↔ populationGain S τ D = z := by
  apply holds_assembleGainGraph hd hτ D hunit hinj
  intro next _
  rw [holds_gainGraph, sumKernelTree_correct]

/-- The generated polynomial sign test answers the original population
recovery question for every finite width in the requested range. -/
theorem antipodalRecovery_decide {d : ℕ} {S τ ε : ℝ}
    (hd : 4 ≤ d) (hS : 0 < S) (hS' : S < 1) (hτ : 0 < τ) (hε : ε < 1) :
    (dictionaryRecoveryFormula (dictionaryGainGraph d)).eliminate.run (recoveryParameters S τ ε) = true ↔
      AllOptimizersRecover d S τ ε := by
  apply dictionaryRecoveryFormula_correct hS hS' hτ hε
  intro _ z D hunit hinj
  exact dictionaryGainGraph_correct ((show 2 ≤ 4 by decide).trans hd) hτ D hunit hinj

end

end MAIS.O45GainGraph

#print axioms MAIS.O45GainGraph.holds_assembleGainGraph

#print axioms MAIS.O45GainGraph.dictionaryGainGraph_correct
#print axioms MAIS.O45GainGraph.antipodalRecovery_decide
