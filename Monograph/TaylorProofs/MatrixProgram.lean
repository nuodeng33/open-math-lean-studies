module

public import Extensions.MultiplicationUniversalQuery
import all Extensions.MultiplicationUniversalQuery
public import MatrixCertificates.Taylor32Cost
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Uniform evaluation programs on all real matrices and exact Taylor cost. -/
@[expose] public section
namespace MultiplicationBudget.MatrixProgram
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000
open MultiplicationBudget.UniversalQuery MultiplicationBudget.Normal
noncomputable section

variable {A : Type*} [Ring A] [Algebra ℝ A]

def combination : List A → List ℝ → A
  | b :: bs, c :: cs => c • b + combination bs cs
  | _,_ => 0

def operand {k : ℕ} (w : Row k) (bs : List A) : A :=
  algebraMap ℝ A w.1 + combination bs (List.ofFn w.2).reverse

def execute {k : ℕ} (bs : List A) : (n : ℕ) → Weights k n → A
  | 0,w => operand w bs
  | n+1,w => execute (k := k+1) (operand w.1 bs * operand w.2.1 bs :: bs) n w.2.2

lemma map_combination (x : A) (bs : List ℝ[X]) (cs : List ℝ) :
    combination (bs.map (aeval x)) cs = aeval x (linearPart bs cs) := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp [combination,linearPart]
  | cons b bs ih => cases cs <;> simp [combination,linearPart,ih]

lemma map_operand (x : A) {k : ℕ} (bs : List ℝ[X]) (w : Row k) :
    operand w (bs.map (aeval x)) = aeval x (row w bs) := by
  simp [operand,row,map_combination]

theorem map_execute (x : A) {k : ℕ} (bs : List ℝ[X]) (n : ℕ) (w : Weights k n) :
    execute (bs.map (aeval x)) n w = aeval x (run bs n w) := by
  induction n generalizing k bs with
  | zero => exact map_operand x bs w
  | succ n ih =>
    rw [execute,run,← ih,List.map_cons,map_mul,map_operand,map_operand]

def output {n : ℕ} (w : Weights 1 n) (x : A) : A := execute [x] n w

theorem output_eq {n : ℕ} (w : Weights 1 n) (x : A) :
    output w x = aeval x (run [Polynomial.X] n w) := by
  simpa only [output,List.map_cons,List.map_nil,aeval_X] using map_execute x [Polynomial.X] n w

lemma uniform_iff [Nontrivial A] {n : ℕ} (w : Weights 1 n) (p : ℝ[X]) :
    (∀ x : A, output w x = aeval x p) ↔ run [Polynomial.X] n w = p := by
  constructor
  · intro h
    apply Polynomial.funext
    intro t
    have ht := h (algebraMap ℝ A t)
    rw [output_eq,aeval_algebraMap_apply_eq_algebraMap_eval,
      aeval_algebraMap_apply_eq_algebraMap_eval] at ht
    exact (algebraMap ℝ A).injective ht
  · intro h x
    rw [output_eq,h]

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem fixed_size (d : ℕ) (hd : 0 < d) (n : ℕ) (p : ℝ[X]) :
    Computes (inputs ℝ) n p ↔ ∃ w : Weights 1 n, ∀ x : Square d, output w x = aeval x p := by
  let : NeZero d := ⟨hd.ne'⟩
  rw [inputs_eq,computes_iff_run]
  exact exists_congr fun w => (uniform_iff (A := Square d) w p).symm

theorem all_sizes (n : ℕ) (p : ℝ[X]) :
    Computes (inputs ℝ) n p ↔
    ∃ w : Weights 1 n, ∀ (d : ℕ) (x : Square d), output w x = aeval x p := by
  constructor
  · intro h
    rw [inputs_eq,computes_iff_run] at h
    obtain ⟨w,hw⟩ := h
    exact ⟨w,fun d x => by rw [output_eq,hw]⟩
  · rintro ⟨w,h⟩
    exact (fixed_size 1 (by decide) n p).mpr ⟨w,h 1⟩

theorem matrix_taylor_exact :
    (∃ w : Weights 1 6, ∀ (d : ℕ) (x : Square d), output w x = aeval x Taylor32.expPoly) ∧
    ∀ (d : ℕ), 0 < d → ∀ (n : ℕ) (w : Weights 1 n),
      (∀ x : Square d, output w x = aeval x Taylor32.expPoly) → 6 ≤ n := by
  refine ⟨(all_sizes 6 _).mp Taylor32.exact_cost.1,fun d hd n w hw => ?_⟩
  exact Taylor32.exact_cost.2 _ ((fixed_size d hd n _).mpr ⟨w,hw⟩)

end

end MultiplicationBudget.MatrixProgram
