module

public import BCWire.BWire
public import BCWire.CWire

/-! PAIR-CHARTS. The full raw images retain the distance formulas, even when lower-degree outputs are included. -/
@[expose] public section
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open AScalar BCScalar

open Metric

def original : Kind → (Fin 35 → ℝ) → ℝ[X]
  | .B => B.original
  | .C => C.original

def imageSet (s : Kind) := Set.range (fun v => BCScalar.coeffs (original s v))

lemma nonempty_image (s : Kind) : (imageSet s).Nonempty := ⟨_,0,rfl⟩

theorem path_formula (s : Kind) (P : ℝ[X]) :
    BCScalar.Path s P ↔ P.natDegree = 32 ∧ ∃ v, v 1 = 0 ∧ original s v = P := by
  cases s
  · exact B.path_iff
  exact C.path_iff

lemma lower_output (s : Kind) (v : Fin 35 → ℝ) :
    BCScalar.coeffs (original s v) ∈ closure (BCScalar.outputs s) := by
  cases s
  · exact B.mem_closure v
  exact C.mem_closure v

theorem raw_closure (s : Kind) : closure (imageSet s) = closure (BCScalar.outputs s) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨v,rfl⟩
    exact lower_output s v
  rintro _ ⟨P,h,rfl⟩
  obtain ⟨_,v,_,rfl⟩ := (path_formula s P).mp h
  exact ⟨v,rfl⟩

def value (s : Kind) (y : Coefficients) :=
  ⨅ z : Affine s, infDist (y-product z.x z.a z.t) (oldSpace z.x z.t)

theorem raw_distance (s : Kind) (y : Coefficients) :
    infDist y (imageSet s) = value s y := by
  rw [←infDist_closure,raw_closure]
  exact BCScalar.distance_formula s y

end
end MultiplicationBudget.BCWire
