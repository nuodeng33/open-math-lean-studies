module

public import TensorFrontiers.TR19.Grid.Finite
public import TensorFrontiers.TR19.Grid.Rounding

/-!
# Relating grid scores to real tensor contractions

Normalizing an integer tensor and each integer input turns the rational
objective into the square of a real unit contraction. Rounding works on
the tensor coordinates and independently on every input vector.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Grid

variable {d : ℕ} (n : Fin d → ℕ)

/-- Normalize each factor of a tuple of integer inputs. -/
def directions (y : IntInputs n) : Inputs n := fun i => direction (y i)

theorem score_eq (A : IntTensor n) (y : IntInputs n) :
    (score n A y : ℝ) = contract n (direction A) (directions n y) ^ 2 := by
  have heq : contract n (direction A) (directions n y) =
      (∑ a, (A a : ℝ) * ∏ i, (y i (a i) : ℝ)) / (length A * ∏ i, length (y i)) := by
    unfold contract directions direction
    simp_rw [Finset.prod_div_distrib, div_mul_div_comm, ← Finset.sum_div]
  rw [heq, div_pow, mul_pow, ← Finset.prod_pow]
  simp_rw [length_sq]
  unfold score
  push_cast
  rfl

theorem tensor_unit {K : ℕ} {A : IntTensor n} (hA : A ∈ tensors n K) :
    frobSq n (direction A) = 1 :=
  direction_unit A ((mem_tensors n K A).mp hA).1

theorem inputs_unit {K : ℕ} {y : IntInputs n} (hy : y ∈ inputs n K) :
    unitInputs n (directions n y) :=
  fun i => direction_unit (y i) (((mem_inputs n K y).mp hy).1 i)

theorem tensor_approx (K : ℕ) (hK : 1 ≤ K) {T : Tensor n} (hT : frobSq n T = 1) :
    ∃ A ∈ tensors n K, ∀ a, |direction A a - T a| ≤ ((Fintype.card (Index n) : ℝ) + 1) / K := by
  obtain ⟨A,hne,hbox,hclose⟩ := round_unit K hK (x := T) hT
  exact ⟨A, (mem_tensors n K A).mpr ⟨hne,hbox⟩, hclose⟩

theorem inputs_approx (K : ℕ) (hK : 1 ≤ K) {x : Inputs n} (hx : unitInputs n x) :
    ∃ y ∈ inputs n K, ∀ i j, |directions n y i j - x i j| ≤ ((n i : ℝ) + 1) / K := by
  choose y hne hbox hclose using fun i => round_unit K hK (hx i)
  refine ⟨y, (mem_inputs n K y).mpr ⟨hne,hbox⟩, ?_⟩
  simpa [directions] using hclose

theorem inputs_nonempty (hn : ∀ i, 0 < n i) (K : ℕ) (hK : 1 ≤ K) :
    (inputs n K).Nonempty := by
  obtain ⟨x,hx⟩ := unitInputs_nonempty n hn
  obtain ⟨y,hy,-⟩ := inputs_approx n K hK hx
  exact ⟨y,hy⟩

theorem tensors_nonempty (hn : ∀ i, 0 < n i) (K : ℕ) (hK : 1 ≤ K) :
    (tensors n K).Nonempty := by
  obtain ⟨T,hT⟩ := unitTensors_nonempty n hn
  obtain ⟨A,hA,-⟩ := tensor_approx n K hK hT
  exact ⟨A,hA⟩

end TensorFrontiers.TR19.Grid
