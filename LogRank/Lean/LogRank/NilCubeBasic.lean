module

public import LogRank.NilProjection

/-! Vertices of a cube at scale τ. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

def nodes (Z : Type) [DecidableEq Z] (τ : ℝ) (x : Finset Z) (i : Z) : ℝ :=
  if i ∈ x then τ else 0

@[simp] theorem nodes_empty (Z : Type) [DecidableEq Z] (τ : ℝ) :
    nodes Z τ ∅ = 0 := by
  funext i
  simp [nodes]

@[simp] theorem nodes_univ (Z : Type) [DecidableEq Z] [Fintype Z] (τ : ℝ) :
    nodes Z τ Finset.univ = fun _ => τ := by
  funext i
  simp [nodes]

variable {Z : Type} [DecidableEq Z] {τ : ℝ} {x : Finset Z} {i : Z}

theorem nodes_of_mem (h : i ∈ x) : nodes Z τ x i = τ := ite_eq_left h

theorem nodes_of_notMem (h : i ∉ x) : nodes Z τ x i = 0 := ite_eq_right h

theorem nodes_choice (τ : ℝ) (x : Finset Z) (i : Z) :
    nodes Z τ x i = 0 ∨ nodes Z τ x i = τ := by
  by_cases h : i ∈ x
  · exact Or.inr (nodes_of_mem h)
  · exact Or.inl (nodes_of_notMem h)

theorem nodes_nonneg (ht : 0 ≤ τ) (x : Finset Z) (i : Z) :
    0 ≤ nodes Z τ x i := by
  unfold nodes
  split <;> first | exact ht | exact le_rfl

theorem nodes_le (ht : 0 ≤ τ) (x : Finset Z) (i : Z) :
    nodes Z τ x i ≤ τ := by
  unfold nodes
  split <;> first | exact ht | exact le_rfl

end LogRank.NilTest
