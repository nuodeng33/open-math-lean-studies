import CubicCritical

namespace CubicReturn

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- An entry in a direction that is forced zero or is bounded by the
    normalized cubic test along the associated unit tangent direction. -/
def Quiet (b : ℝ) : Prop := b = 0 ∨ peakTest b

theorem quietZero {b : ℝ} (hb : Quiet b) : b = 0 :=
  hb.elim id peakZero

def Input (I K L : Type*) := Option I → Option K → Option L → ℝ

structure Conditions (x : Input I K L) (v w : ℝ) : Prop where
  base : x none none none = 1
  left : ∀ i, Quiet (x (some i) none none)
  middle : ∀ k, Quiet (x none (some k) none)
  right : ∀ l, Quiet (x none none (some l))
  a : mass (fun k l => x none (some k) (some l)) = v^2
  b : mass (fun i k => x (some i) (some k) none) = v^2
  c : mass (fun i l => x (some i) none (some l)) = v^2
  d : mass (fun i (p : K × L) => x (some i) (some p.1) (some p.2)) = w^2

def slices (x : Input I K L) : Leaf I K L where
  a k l := x none (some k) (some l)
  b i k := x (some i) (some k) none
  c i l := x (some i) none (some l)
  d i p := x (some i) (some p.1) (some p.2)

theorem slicesEqual {x : Input I K L} {v w : ℝ} (h : Conditions x v w) :
    (slices x).val = x := by
  funext i k l
  cases i <;> cases k <;> cases l
  · exact h.base.symm
  · exact (quietZero (h.right _)).symm
  · exact (quietZero (h.middle _)).symm
  · rfl
  · exact (quietZero (h.left _)).symm
  all_goals rfl

theorem slicesNorm {x : Input I K L} {v w : ℝ} (h : Conditions x v w) :
    LeafNorm (slices x) v w := ⟨h.a,h.b,h.c,h.d⟩

def energy (x : Input I K L) := ∑ i, ∑ k, ∑ l, x i k l ^ 2

theorem energySlices {x : Input I K L} {v w : ℝ} (h : Conditions x v w) :
    (slices x).total = energy x := by rw [Leaf.total,slicesEqual h];rfl

end CubicReturn
