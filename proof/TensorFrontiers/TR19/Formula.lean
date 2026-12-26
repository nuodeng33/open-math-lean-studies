module

public import TensorFrontiers.Exact.Atoms
public import TensorFrontiers.TR19.Model

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.Exact StructureCompetition.RealProjection Set
open scoped Polynomial Classical

namespace TensorFrontiers.TR19

/-! Slot labels, integral polynomials, and the sign table for the tensor
threshold. The threshold is retained as the only free variable. -/

variable {d : ℕ} (n : Fin d → ℕ)

abbrev Entry := Σ i, Fin (n i)
abbrev Slot := Option (Index n ⊕ Entry n)
def level : Slot n := none
def coeff (a : Index n) : Slot n := some (.inl a)
def coord (e : Entry n) : Slot n := some (.inr e)

def readT (u : Slot n → ℝ) : Tensor n := fun a => u (coeff n a)
def readX (u : Slot n → ℝ) : Inputs n := fun i j => u (coord n ⟨i,j⟩)

def write (t : ℝ) (T : Tensor n) (x : Inputs n) : Slot n → ℝ
  | none => t
  | some (.inl a) => T a
  | some (.inr ⟨i,j⟩) => x i j

def sphere : ZPoly (Slot n) :=
  (∑ a, MvPolynomial.X (coeff n a) ^ 2) - 1

def factor (i : Fin d) : ZPoly (Slot n) :=
  (∑ j, MvPolynomial.X (coord n ⟨i,j⟩) ^ 2) - 1

def testForm : ZPoly (Slot n) :=
  (∑ a, MvPolynomial.X (coeff n a) * ∏ i, MvPolynomial.X (coord n ⟨i, a i⟩)) ^ 2 -
    MvPolynomial.X (level n)

def checks : Test (Slot n) :=
  (Test.each fun i => Test.eqZero (factor n i)).implies (Test.leZero (testForm n))

def inner : Test (Slot n) :=
  (Test.eqZero (sphere n)).both (Test.everyBlock (labels (coord n)) (checks n))

def table : Test (Slot n) := Test.someBlock (labels (coeff n)) (inner n)

theorem checks_sound : (checks n).Sound :=
  (Test.each_sound fun _ => Test.eqZero_sound _).implies (Test.leZero_sound _)

theorem inner_sound : (inner n).Sound :=
  (Test.eqZero_sound _).both ((checks_sound n).everyBlock _)

theorem table_sound : (table n).Sound := (inner_sound n).someBlock _

theorem checks_iff (u : Slot n → ℝ) :
    (checks n).accepts u ↔
      (unitInputs n (readX n u) → (contract n (readT n u) (readX n u))^2 ≤ u (level n)) := by
  simp [checks, Test.implies, Test.each, Test.eqZero, Test.leZero, factor, testForm,
    sub_eq_zero, unitInputs, readX, readT, contract]

def feasibleAt (T : Tensor n) (s : ℝ) :=
  frobSq n T = 1 ∧ ∀ x, unitInputs n x → (contract n T x)^2 ≤ s

theorem inner_iff (u : Slot n → ℝ) :
    (inner n).accepts u ↔ feasibleAt n (readT n u) (u (level n)) := by
  have hf : (Test.eqZero (sphere n)).accepts u ↔ frobSq n (readT n u) = 1 := by
    simp [Test.eqZero, sphere, frobSq, readT, sub_eq_zero]
  unfold inner Test.both
  dsimp only
  rw [hf, Test.everyBlock_iff (checks_sound n)]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro H x hx
    let v := write n (u (level n)) (readT n u) x
    have hv : Test.Fixed (labels (coord n)) u v := by
      rintro (_ | (a | e)) hi
      · rfl
      · rfl
      exact (hi ((mem_labels _ _).mpr ⟨e, rfl⟩)).elim
    exact (checks_iff _ _).mp (H v hv) hx
  · intro H v hv
    have ht : readT n v = readT n u := by
      funext a
      exact hv (coeff n a) (by simp [coeff, coord])
    have hs := hv (level n) (by simp [level, coord])
    rw [checks_iff, ht, hs]
    exact H _

theorem table_iff (u : Slot n → ℝ) : (table n).accepts u ↔ Cut n (u (level n)) := by
  rw [table, Test.someBlock_iff (inner_sound n)]
  constructor
  · rintro ⟨v, hv, ht⟩
    rw [inner_iff, hv (level n) (by simp [level, coeff])] at ht
    exact ⟨readT n v, ht⟩
  · rintro ⟨T, h⟩
    let v := write n (u (level n)) T (readX n u)
    refine ⟨v, ?_, (inner_iff n v).mpr h⟩
    rintro (_ | (a | e)) hi
    · rfl
    · exact (hi ((mem_labels _ _).mpr ⟨a, rfl⟩)).elim
    rfl

/-- Only dimensions, polynomial operations, finite comparisons and
univariate real roots enter this definition. -/
def ratio := Real.sqrt ((table n).firstRoot (level n))

variable (hn : ∀ i, 0 < n i)
include hn

theorem selected (s : ℝ) : (table n).accepts (axis (level n) s) ↔ tau n ^ 2 ≤ s := by
  rw [table_iff, axis_self, cut_iff n hn]

theorem squared : (table n).firstRoot (level n) = tau n ^ 2 :=
  Test.firstRoot_eq (table_sound n) (selected n hn)

theorem exact_ratio : ratio n = tau n := by
  rw [ratio, squared n hn, Real.sqrt_sq (tau_pos n hn).le]

theorem sharp :
    IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
      (ratio n) ∧
    (∃ T : Tensor n, frobSq n T = 1 ∧ spectral n T = ratio n) := by
  rw [exact_ratio n hn]
  exact ⟨tau_isGreatest n hn, tau_attained n hn⟩

theorem polynomial_certificate :
    ∃ p ∈ (table n).polynomials (level n), p ≠ 0 ∧
      p.eval₂ (Int.castRingHom ℝ) (tau n ^ 2) = 0 :=
  Test.integer_root (table_sound n) (selected n hn)

end TensorFrontiers.TR19
