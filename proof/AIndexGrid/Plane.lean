module

public import AIndexGrid.Fill
public import AEndWinding.CirclePath

@[expose] public section
namespace MultiplicationBudget.AIndexGrid
open unitInterval Set Finset
open scoped BigOperators
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def normalized (z : ℂ) : Circle :=
  if h : z=0 then 1 else ⟨z/(‖z‖:ℂ),mem_sphere_zero_iff_norm.2 (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr h))⟩

def phase (z : ℂ) : AddCircle (2*Real.pi) := AddCircle.homeomorphCircle'.symm (normalized z)

theorem normalized_cont : ContinuousOn normalized {z : ℂ | z≠0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := {z : ℂ | z≠0}
  have h : ContinuousOn (fun z : ℂ => z/(‖z‖:ℂ)) S :=
    continuous_id.continuousOn.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      (fun z hz => by exact_mod_cast norm_ne_zero_iff.mpr hz)
  have hm (z : S) : (z:ℂ)/(‖(z:ℂ)‖:ℂ) ∈ Metric.sphere (0:ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr z.property))
  have hh : Continuous (fun z : S => (⟨(z:ℂ)/(‖(z:ℂ)‖:ℂ),hm z⟩ : Circle)) :=
    h.domRestrict.subtype_mk hm
  have he : (fun z : S => normalized (z:ℂ)) =
      (fun z : S => (⟨(z:ℂ)/(‖(z:ℂ)‖:ℂ),hm z⟩ : Circle)) := by
    funext z
    apply Circle.ext
    simp [normalized,show (z:ℂ) ≠ 0 from z.property]
  change Continuous (fun z : S => normalized (z:ℂ))
  rw [he]
  exact hh

theorem phase_cont : ContinuousOn phase {z : ℂ | z≠0} :=
  AddCircle.homeomorphCircle'.symm.continuous.comp_continuousOn normalized_cont

def linear (a b : ℝ) (t : I) : ℝ := a+(b-a)*(t:ℝ)
@[simp] theorem linear_zero (a b : ℝ) : linear a b 0 = a := by simp [linear]
@[simp] theorem linear_one (a b : ℝ) : linear a b 1 = b := by simp [linear]

def pointH (X Y : ℕ → ℝ) (i j : ℕ) (t : I) : ℝ × ℝ := (linear (X i) (X (i+1)) t,Y j)
def pointV (X Y : ℕ → ℝ) (i j : ℕ) (t : I) : ℝ × ℝ := (X i,linear (Y j) (Y (j+1)) t)
def pointCell (X Y : ℕ → ℝ) (i j : ℕ) (t : I × I) : ℝ × ℝ :=
  (linear (X i) (X (i+1)) t.1,linear (Y j) (Y (j+1)) t.2)

theorem continuous_pointH (X Y : ℕ → ℝ) (i j : ℕ) : Continuous (pointH X Y i j) := by
  unfold pointH linear; fun_prop
theorem continuous_pointV (X Y : ℕ → ℝ) (i j : ℕ) : Continuous (pointV X Y i j) := by
  unfold pointV linear; fun_prop
theorem continuous_pointCell (X Y : ℕ → ℝ) (i j : ℕ) : Continuous (pointCell X Y i j) := by
  unfold pointCell linear; fun_prop

structure PlaneData where
  X : ℕ → ℝ
  Y : ℕ → ℝ
  D : Set (ℝ × ℝ)
  field : ℝ × ℝ → ℂ
  fieldContinuous : ContinuousOn field D
  hEdge : ∀ i j t, pointH X Y i j t ∈ D ∧ field (pointH X Y i j t) ≠ 0
  vEdge : ∀ i j t, pointV X Y i j t ∈ D ∧ field (pointV X Y i j t) ≠ 0

namespace PlaneData
variable (P : PlaneData)

def direction (q : ℝ × ℝ) : AddCircle (2*Real.pi) := phase (P.field q)

theorem direction_cont : ContinuousOn P.direction {q | q ∈ P.D ∧ P.field q ≠ 0} := by
  apply phase_cont.comp (P.fieldContinuous.mono _)
  · intro q hq; exact hq.2
  · intro q hq; exact hq.1

def edges : EdgeGrid (2*Real.pi) where
  vertex i j := P.direction (P.X i,P.Y j)
  horizontal i j := {
    toFun t := P.direction (pointH P.X P.Y i j t)
    continuous_toFun := P.direction_cont.comp_continuous (continuous_pointH ..) (P.hEdge i j)
    source' := by simp [pointH]
    target' := by simp [pointH] }
  vertical i j := {
    toFun t := P.direction (pointV P.X P.Y i j t)
    continuous_toFun := P.direction_cont.comp_continuous (continuous_pointV ..) (P.vEdge i j)
    source' := by simp [pointV]
    target' := by simp [pointV] }

def fill (i j : ℕ) (hc : ∀ t, pointCell P.X P.Y i j t ∈ P.D ∧
    P.field (pointCell P.X P.Y i j t) ≠ 0) : P.edges.Filled i j where
  map := ⟨fun t => P.direction (pointCell P.X P.Y i j t),
    P.direction_cont.comp_continuous (continuous_pointCell ..) hc⟩
  bottom := by intro t; change P.direction (pointCell P.X P.Y i j (t,0)) = P.direction (pointH P.X P.Y i j t); simp [pointCell,pointH]
  right := by intro t; change P.direction (pointCell P.X P.Y i j (1,t)) = P.direction (pointV P.X P.Y (i+1) j t); simp [pointCell,pointV]
  top := by intro t; change P.direction (pointCell P.X P.Y i j (t,1)) = P.direction (pointH P.X P.Y i (j+1) t); simp [pointCell,pointH]
  left := by intro t; change P.direction (pointCell P.X P.Y i j (0,t)) = P.direction (pointV P.X P.Y i j t); simp [pointCell,pointV]

theorem winding_exception (m n : ℕ) (E : Finset (ℕ × ℕ))
    (hE : E ⊆ (range m).product (range n))
    (hgood : ∀ i ∈ range m, ∀ j ∈ range n, (i,j) ∉ E → ∀ t,
      pointCell P.X P.Y i j t ∈ P.D ∧ P.field (pointCell P.X P.Y i j t) ≠ 0) :
    loopWinding (P.edges.outerLoop m n) = ∑ ij ∈ E, loopWinding (P.edges.faceLoop ij.1 ij.2) := by
  apply P.edges.filled_grid_exception m n E hE
  intro i hi j hj hn
  exact ⟨P.fill i j (hgood i hi j hj hn)⟩
end PlaneData
end
end MultiplicationBudget.AIndexGrid
