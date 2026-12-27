module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.Linarith

/-! Generic sections of one nonzero polynomial. The exceptional set
of triples is determined before the remaining labels are selected. -/
@[expose] public section
namespace MultiplicationBudget.FixedA
open MvPolynomial Set
noncomputable section

variable {τ : Type} [Fintype τ]

theorem principal_open_dense (P : MvPolynomial τ ℝ) (hp : P ≠ 0) :
    IsOpen {x | eval x P ≠ 0} ∧ Dense {x | eval x P ≠ 0} := by
  refine ⟨isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const, ?_⟩
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  let s : τ → Set ℝ := fun i => Ioo (x i - ε) (x i + ε)
  have hs : ∀ i, (s i).Infinite := fun i => Set.Ioo_infinite (by linarith)
  by_contra miss
  apply hp
  apply MvPolynomial.funext_set s hs
  intro v hv
  rw [map_zero]
  by_contra hne
  refine miss ⟨v, hne, (dist_pi_lt_iff hε).mpr ?_⟩
  intro i
  obtain ⟨h₁,h₂⟩ := hv i (Set.mem_univ i)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

abbrev Triple := Fin 3 → ℝ

def Good (G : MvPolynomial (Fin 3) ℝ) : Set Triple :=
  {x | eval x G ≠ 0} ∩ {x | 0 < x 0}

def General (G : MvPolynomial (Fin 3) ℝ) : Prop :=
  G ≠ 0 ∧ IsOpen (Good G) ∧ {x : Triple | 0 < x 0} ⊆ closure (Good G) ∧ (Good G).Nonempty

theorem general_of_ne_zero {G : MvPolynomial (Fin 3) ℝ} (hG : G ≠ 0) :
    General G := by
  have ho : IsOpen {x : Triple | 0 < x 0} :=
    isOpen_lt continuous_const (continuous_apply (0 : Fin 3))
  obtain ⟨op,dense⟩ := principal_open_dense G hG
  have h : {x : Triple | 0 < x 0} ⊆ closure (Good G) :=
    fun x hx => ho.closure_inter ⟨dense x, hx⟩
  let y : Triple := fun _ => 1
  have hy : y ∈ closure (Good G) := h (show 0 < y 0 from zero_lt_one)
  exact ⟨hG,op.inter ho,h,Set.nonempty_of_mem hy |>.of_closure⟩

omit [Fintype τ] in
private theorem substituted {σ : Type} (P : MvPolynomial τ ℝ)
    (g : τ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    eval x (eval₂Hom C g P) = eval (fun i => eval x (g i)) P := by
  rw [MvPolynomial.map_eval₂Hom]
  have h : (eval x).comp C = RingHom.id ℝ := by
    ext u
    simp
  rw [h]
  rfl

/-- Restrict a rational principal open to an open dense set of positive
triples. Over every triple in that set its remaining labels form another
nonempty open dense principal set, using the very same test polynomial. -/
theorem fixed_general (P : MvPolynomial (Fin 3 ⊕ τ) ℚ) (hP : P ≠ 0) :
    ∃ G : MvPolynomial (Fin 3) ℝ, General G ∧
    ∀ x ∈ Good G, ∃ Q : MvPolynomial τ ℝ, Q ≠ 0 ∧
      IsOpen {y | eval y Q ≠ 0} ∧ Dense {y | eval y Q ≠ 0} ∧
      (∀ y, eval y Q = eval₂Hom (Rat.castHom ℝ) (Sum.elim x y) P) := by
  let R := MvPolynomial.map (Rat.castHom ℝ) P
  have hR : R ≠ 0 := by
    intro hz
    apply hP
    apply MvPolynomial.map_injective (Rat.castHom ℝ) (Rat.castHom ℝ).injective
    rw [map_zero]
    exact hz
  obtain ⟨u,hu⟩ := (principal_open_dense R hR).2.nonempty
  let x₀ : Triple := fun i => u (.inl i)
  let y₀ : τ → ℝ := fun i => u (.inr i)
  let G : MvPolynomial (Fin 3) ℝ := eval₂Hom C (Sum.elim X (fun j => C (y₀ j))) R
  have left (x : Triple) : eval x G = eval (Sum.elim x y₀) R := by
    unfold G
    rw [substituted]
    have e : (fun i => eval x (Sum.elim X (fun j => C (y₀ j)) i)) = Sum.elim x y₀ := by
      funext i
      cases i <;> simp
    rw [e]
  have hG : G ≠ 0 := by
    intro hz
    have eu : Sum.elim x₀ y₀ = u := by
      funext i
      cases i <;> rfl
    have test := left x₀
    rw [eu,hz,map_zero] at test
    exact hu test.symm
  refine ⟨G,general_of_ne_zero hG,?_⟩
  intro x hx
  let Q : MvPolynomial τ ℝ := eval₂Hom C (Sum.elim (fun i => C (x i)) X) R
  have right (y : τ → ℝ) : eval y Q = eval (Sum.elim x y) R := by
    unfold Q
    rw [substituted]
    have e : (fun i => eval y (Sum.elim (fun j => C (x j)) X i)) = Sum.elim x y := by
      funext i
      cases i <;> simp
    rw [e]
  have hQ : Q ≠ 0 := by
    intro hz
    apply hx.1
    rw [left, ← right, hz, map_zero]
  obtain ⟨op,dense⟩ := principal_open_dense Q hQ
  refine ⟨Q,hQ,op,dense,?_⟩
  intro y
  rw [right]
  exact MvPolynomial.eval_map _ _ _

#print axioms MultiplicationBudget.FixedA.principal_open_dense
#print axioms MultiplicationBudget.FixedA.general_of_ne_zero
#print axioms MultiplicationBudget.FixedA.fixed_general
end
end MultiplicationBudget.FixedA
