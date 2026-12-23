module

public import SignBudget.Statement
public import SignBudget.Concrete
public import Mathlib.Topology.ContinuousMap.Compact

/-!
The real parameter space retains all padded rows of the MF-01 compiler.
A slot set to zero still belongs to the same graph. No multiplication
of two input-dependent registers is added by specializing a slot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget SignBudget.Pencil SignBudget.Pencil.Compiler

namespace SignCompetition

abbrev Params (m : ℕ) := Fin (width m) → ℝ

def program (m : ℕ) (z : Params m) : Poly :=
  readout X (weights (slots m z)) m

theorem program_feasible (m : ℕ) (z : Params m) : Feasible m (program m z) :=
  readout_feasible _ _

theorem program_encode (m : ℕ) (c : ℕ → ℕ → ℝ) :
    program m (encode m c) = readout X (weights c) m := by
  have hs : weights (slots m (encode m c)) = slots m (encode m (weights c)) := by
    funext j i
    simp only [Compiler.weights, row, slots]
    split <;> simp [encode, Compiler.weights, row]
  rw [program, hs, readout_encode]

theorem compile {m : ℕ} {p : Poly} (hp : Feasible m p) :
    ∃ z : Params m, program m z = p := by
  obtain ⟨c, hc⟩ := readout_complete hp
  exact ⟨encode m c, (program_encode m c).trans hc⟩

theorem program_range (m : ℕ) : range (program m) = {p | Feasible m p} :=
  Set.ext fun _ => ⟨by rintro ⟨z, rfl⟩; exact program_feasible m z, compile⟩

/-- Equality at every target and tolerance, before taking any infimum. -/
theorem program_errors (m : ℕ) (δ : ℝ) :
    {ε | ∃ z : Params m, Fits (program m z) δ ε} = errors m δ := by
  ext ε
  constructor
  · rintro ⟨z, h⟩
    exact ⟨_, program_feasible m z, h⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨z, rfl⟩ := compile hp
    exact ⟨z, h⟩

/-- Even an arbitrary indexed family of witnesses compiles into one graph.
This quantifier does not assert continuity of a choice of weights. -/
theorem compile_family {I : Type*} {m : ℕ} (p : I → Poly)
    (hp : ∀ i, Feasible m (p i)) :
    ∃ z : I → Params m, ∀ i, program m (z i) = p i :=
  Classical.axiomOfChoice (fun i => compile (hp i))

def coord (m i : ℕ) : MvPolynomial (Fin (width m)) ℝ :=
  MvPolynomial.map (Center.atGap 0) ((Center.universal m).coeff i)

theorem program_coeff (m i : ℕ) (z : Params m) :
    (program m z).coeff i = MvPolynomial.eval z (coord m i) := by
  rw [program, ← Center.universal_map m 0 z, coeff_map]
  rfl

theorem continuous_coeff (m i : ℕ) :
    Continuous (fun z => (program m z).coeff i) := by
  simp_rw [program_coeff]
  exact MvPolynomial.continuous_eval _

theorem continuous_eval {T : Type*} [TopologicalSpace T] {m : ℕ}
    {z : T → Params m} {x : T → ℝ} (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun t => (program m (z t)).eval (x t)) := by
  have he (t : T) : (program m (z t)).eval (x t) =
      ∑ i ∈ Finset.range (2^m+1), (program m (z t)).coeff i * (x t)^i :=
    eval_eq_sum_range' (Nat.lt_succ_of_le (program_feasible m (z t)).bound) _
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => ((continuous_coeff m i).comp hz).mul (hx.pow _)

/-- Coordinates on the **actual** two intervals, with the two one-sided
values retained separately at the limiting gap zero. -/
abbrev Trace (a : ℝ) := C(Icc a 1, ℝ × ℝ)

def view (a : ℝ) (p : Poly) : Trace a :=
  ⟨fun x => (p.eval x.val, p.eval (-x.val)),
    (p.continuous.comp continuous_subtypeVal).prodMk
      (p.continuous.comp continuous_subtypeVal.neg)⟩

def goal (a : ℝ) : Trace a := ContinuousMap.const _ (1, -1)

def output (m : ℕ) (a : ℝ) (z : Params m) := view a (program m z)

theorem continuous_output (m : ℕ) (a : ℝ) : Continuous (output m a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval (m := m) continuous_fst (continuous_subtypeVal.comp continuous_snd)).prodMk
    (continuous_eval continuous_fst (continuous_subtypeVal.comp continuous_snd).neg)

theorem dist_le_iff {a ε : ℝ} {p : Poly} :
    dist (goal a) (view a p) ≤ ε ↔ Fits p a ε := by
  rw [dist_comm]
  by_cases he : 0 ≤ ε
  · rw [ContinuousMap.dist_le he]
    simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, goal, view, ContinuousMap.const_apply,
      ContinuousMap.coe_mk, sub_neg_eq_add, Fits, he, true_and, Subtype.forall]
  · exact iff_of_false (fun h => he (dist_nonneg.trans h)) (fun h => he h.1)

theorem dist_eq_worst {a : ℝ} (ha : 0 < a) (hb : a < 1) (p : Poly) :
    dist (goal a) (view a p) = MF01.worst p a :=
  le_antisymm (dist_le_iff.mpr (MF01.worst_fits p ha hb))
    (MF01.worst_le ha hb (dist_le_iff.mp le_rfl))

theorem distance_to_programs (m : ℕ) (a : ℝ) :
    Metric.infDist (goal a) (range (output m a)) = E m a := by
  apply le_antisymm
  · apply le_E
    intro p hp ε he
    obtain ⟨z, rfl⟩ := compile hp
    exact (Metric.infDist_le_dist_of_mem (mem_range_self z)).trans (dist_le_iff.mpr he)
  · apply (Metric.le_infDist (range_nonempty _)).mpr
    rintro _ ⟨z, rfl⟩
    exact E_le (program_feasible m z) (dist_le_iff.mp le_rfl)

end SignCompetition
