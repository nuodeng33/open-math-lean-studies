module

public import AIndexGrid.Paths

@[expose] public section
namespace MultiplicationBudget.AIndexGrid
open unitInterval Set Finset
open scoped BigOperators
open MultiplicationBudget.AEndWinding
noncomputable section
variable {p : ℝ} [Fact (0 < p)]

theorem increment_congr {a b c d : AddCircle p} (γ : Path a b) (δ : Path c d)
    (h : ∀ t, γ t = δ t) : increment γ = increment δ := by
  obtain ⟨α,ha⟩ := path_lift_exists γ
  have hb : ((↑) : ℝ → AddCircle p) ∘ α = δ := ha.trans (funext h)
  rw [increment_eq _ α ha,increment_eq _ α hb]

namespace EdgeGrid
variable (G : EdgeGrid p)
structure Filled (i j : ℕ) where
  map : C(I × I, AddCircle p)
  bottom : ∀ t : I, MultiplicationBudget.AIndexGrid.horizontal map 0 t = G.horizontal i j t
  right : ∀ t : I, MultiplicationBudget.AIndexGrid.vertical map 1 t = G.vertical (i+1) j t
  top : ∀ t : I, MultiplicationBudget.AIndexGrid.horizontal map 1 t = G.horizontal i (j+1) t
  left : ∀ t : I, MultiplicationBudget.AIndexGrid.vertical map 0 t = G.vertical i j t

theorem filled_face_zero {i j : ℕ} (F : G.Filled i j) : loopWinding (G.faceLoop i j) = 0 := by
  have he := cell_balance F.map
  rw [increment_congr _ _ F.bottom,increment_congr _ _ F.right,
    increment_congr _ _ F.top,increment_congr _ _ F.left] at he
  have hh : (loopWinding (G.faceLoop i j) : ℝ) = 0 := by
    rw [face_winding]
    exact he
  exact_mod_cast hh

theorem filled_grid_exception (m n : ℕ) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ (range m).product (range n))
    (fill : ∀ i ∈ range m, ∀ j ∈ range n, (i,j) ∉ E → Nonempty (G.Filled i j)) :
    loopWinding (G.outerLoop m n) = ∑ ij ∈ E, loopWinding (G.faceLoop ij.1 ij.2) := by
  apply G.outer_is_sum_of_exceptional_faces m n E hE
  intro i hi j hj hn
  exact G.filled_face_zero (fill i hi j hj hn).some
end EdgeGrid
end
end MultiplicationBudget.AIndexGrid
