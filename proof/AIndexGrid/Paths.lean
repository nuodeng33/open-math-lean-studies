module

public import AIndexGrid.Grid

@[expose] public section
namespace MultiplicationBudget.AIndexGrid
open unitInterval Set Finset
open scoped BigOperators
open MultiplicationBudget.AEndWinding
noncomputable section
variable {p : ℝ} [Fact (0 < p)]

theorem increment_refl (x : AddCircle p) : increment (Path.refl x) = 0 := by
  let e : ℝ := (AddCircle.equivIco p 0 x : ℝ)
  have he : (e : AddCircle p) = x := AddCircle.coe_equivIco
  let α : C(I,ℝ) := .const _ e
  have hα : ((↑) : ℝ → AddCircle p) ∘ α = Path.refl x := funext fun _ => he
  rw [increment_eq _ α hα]
  change (e-e)/p = 0
  simp

def chain (w : ℕ → AddCircle p) (E : ∀ i : ℕ, Path (w i) (w (i+1))) :
    ∀ n : ℕ, Path (w 0) (w n)
  | 0 => Path.refl (w 0)
  | n+1 => (chain w E n).trans (E n)

theorem chain_increment (w : ℕ → AddCircle p) (E : ∀ i : ℕ, Path (w i) (w (i+1)))
    (n : ℕ) : increment (chain w E n) = ∑ i ∈ range n, increment (E i) := by
  induction n with
  | zero => simp [chain,increment_refl]
  | succ n ih => rw [chain,increment_trans,ih,sum_range_succ]

structure EdgeGrid (p : ℝ) where
  vertex : ℕ → ℕ → AddCircle p
  horizontal : ∀ i j : ℕ, Path (vertex i j) (vertex (i+1) j)
  vertical : ∀ i j : ℕ, Path (vertex i j) (vertex i (j+1))

namespace EdgeGrid
variable (G : EdgeGrid p)

def hInc (i j : ℕ) : ℝ := increment (G.horizontal i j)
def vInc (i j : ℕ) : ℝ := increment (G.vertical i j)
def faceLoop (i j : ℕ) : Path (G.vertex i j) (G.vertex i j) :=
  (((G.horizontal i j).trans (G.vertical (i+1) j)).trans
    (G.horizontal i (j+1)).symm).trans (G.vertical i j).symm

theorem face_winding (i j : ℕ) : (loopWinding (G.faceLoop i j) : ℝ) =
    balance G.hInc G.vInc i j := by
  rw [← loop_increment]
  simp only [faceLoop,increment_trans,increment_symm,balance,hInc,vInc]
  ring

def horizontalRow (j n : ℕ) : Path (G.vertex 0 j) (G.vertex n j) :=
  chain (fun i => G.vertex i j) (fun i => G.horizontal i j) n

def verticalColumn (i n : ℕ) : Path (G.vertex i 0) (G.vertex i n) :=
  chain (G.vertex i) (G.vertical i) n

def outerLoop (m n : ℕ) : Path (G.vertex 0 0) (G.vertex 0 0) :=
  (((G.horizontalRow 0 m).trans (G.verticalColumn m n)).trans
    (G.horizontalRow n m).symm).trans (G.verticalColumn 0 n).symm

theorem outer_winding (m n : ℕ) : (loopWinding (G.outerLoop m n) : ℝ) =
    boundary G.hInc G.vInc m n := by
  rw [← loop_increment]
  simp only [outerLoop,increment_trans,increment_symm,horizontalRow,verticalColumn,
    chain_increment,boundary,hInc,vInc,sum_sub_distrib]
  ring

theorem outer_is_sum_of_faces (m n : ℕ) :
    loopWinding (G.outerLoop m n) = ∑ i ∈ range m, ∑ j ∈ range n, loopWinding (G.faceLoop i j) := by
  have h : (loopWinding (G.outerLoop m n) : ℝ) =
      ∑ i ∈ range m, ∑ j ∈ range n, (loopWinding (G.faceLoop i j) : ℝ) := by
    simp only [outer_winding,face_winding,grid_balance]
  exact_mod_cast h

theorem outer_is_sum_of_exceptional_faces (m n : ℕ) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ (range m).product (range n))
    (hgood : ∀ i ∈ range m, ∀ j ∈ range n, (i,j) ∉ E → loopWinding (G.faceLoop i j) = 0) :
    loopWinding (G.outerLoop m n) = ∑ ij ∈ E, loopWinding (G.faceLoop ij.1 ij.2) := by
  have h : (loopWinding (G.outerLoop m n) : ℝ) =
      ∑ ij ∈ E, (loopWinding (G.faceLoop ij.1 ij.2) : ℝ) := by
    simp only [outer_winding,face_winding]
    apply grid_exception _ _ _ _ E hE
    intro i hi j hj hn
    rw [← face_winding,hgood i hi j hj hn]
    norm_num
  exact_mod_cast h
end EdgeGrid
end
end MultiplicationBudget.AIndexGrid
