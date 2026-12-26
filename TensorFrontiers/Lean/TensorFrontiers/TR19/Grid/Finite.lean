module

public import TensorFrontiers.TR19.Model
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

/-!
# A finite rational approximation to the squared ratio

The grid searches integer tensors and tuples of integer vectors in a box.
Each tensor and each input vector is required to be nonzero. Both extrema and
the objective are computed in the rationals. Empty grids return zero for
totality. They do not occur for positive dimensions and positive resolution.
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19

variable {d : ℕ} (n : Fin d → ℕ)

namespace Grid

abbrev IntTensor := Index n → ℤ

abbrev IntInputs := ∀ i, Fin (n i) → ℤ

/-- Integer tensors with coordinates in `[-K,K]`, excluding zero. -/
def tensors (K : ℕ) : Finset (IntTensor n) :=
  (Finset.Icc (fun _ : Index n => -(K : ℤ)) (fun _ => (K : ℤ))).erase 0

/-- Every integer input vector has coordinates in `[-K,K]` and is nonzero. -/
def inputs (K : ℕ) : Finset (IntInputs n) :=
  (Finset.Icc (fun (i : Fin d) (_ : Fin (n i)) => -(K : ℤ)) (fun _ _ => (K : ℤ))).filter
    fun x => ∀ i, x i ≠ 0

theorem mem_tensors (K : ℕ) (A : IntTensor n) :
    A ∈ tensors n K ↔ A ≠ 0 ∧ ∀ a, |A a| ≤ K := by
  rw [tensors, Finset.mem_erase, Finset.mem_Icc]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h a => abs_le.mpr ⟨h.1 a, h.2 a⟩,
    fun h => ⟨fun a => (abs_le.mp (h a)).1, fun a => (abs_le.mp (h a)).2⟩⟩

theorem mem_inputs (K : ℕ) (y : IntInputs n) :
    y ∈ inputs n K ↔ (∀ i, y i ≠ 0) ∧ ∀ i j, |y i j| ≤ K := by
  rw [inputs, Finset.mem_filter, Finset.mem_Icc, and_comm]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h i j => abs_le.mpr ⟨h.1 i j, h.2 i j⟩,
    fun h => ⟨fun i j => (abs_le.mp (h i j)).1, fun i j => (abs_le.mp (h i j)).2⟩⟩

/-- Square of the contraction divided by the squared lengths of every argument. -/
def score (A : IntTensor n) (y : IntInputs n) : ℚ :=
  (∑ a, (A a : ℚ) * ∏ i, (y i (a i) : ℚ)) ^ 2 /
    ((∑ a, (A a : ℚ) ^ 2) * ∏ i, ∑ j, (y i j : ℚ) ^ 2)

/-- Maximum for a fixed tensor in the finite problem. -/
def inputMax (K : ℕ) (A : IntTensor n) : ℚ :=
  if h : (inputs n K).Nonempty then (inputs n K).sup' h (score n A) else 0

end Grid

/-- Finite minimum of rational maxima at resolution `K`. -/
def gK (K : ℕ) : ℚ :=
  if h : (Grid.tensors n K).Nonempty then
    (Grid.tensors n K).inf' h (Grid.inputMax n K)
  else 0

namespace Grid

/-- Every trial tensor admits a grid input whose score dominates the finite minimum. -/
theorem exists_input_ge (K : ℕ) {A : IntTensor n} (hA : A ∈ tensors n K)
    (h : (inputs n K).Nonempty) : ∃ y ∈ inputs n K, gK n K ≤ score n A y := by
  have hT : (tensors n K).Nonempty := ⟨A,hA⟩
  have hle : gK n K ≤ inputMax n K A := by
    rw [gK, dite_eq_left hT]
    exact Finset.inf'_le _ hA
  obtain ⟨y,hy,heq⟩ := Finset.exists_mem_eq_sup' h (score n A)
  rw [inputMax, dite_eq_left h, heq] at hle
  exact ⟨y,hy,hle⟩

/-- A minimizing tensor bounds every one of its input scores by the finite minimum. -/
theorem exists_tensor_le (K : ℕ) (h : (tensors n K).Nonempty) :
    ∃ A ∈ tensors n K, ∀ y ∈ inputs n K, score n A y ≤ gK n K := by
  obtain ⟨A,hA,heq⟩ := Finset.exists_mem_eq_inf' h (inputMax n K)
  refine ⟨A,hA,?_⟩
  intro y hy
  rw [gK, dite_eq_left h, heq, inputMax, dite_eq_left (show (inputs n K).Nonempty from ⟨y,hy⟩)]
  exact Finset.le_sup' _ hy

end Grid

end TensorFrontiers.TR19
