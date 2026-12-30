import KSFullHeightGeo

namespace KSHeight
open KSSeed KSOuter
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Probe := Fin 5
abbrev Vec := Fin 4 → ℤ

/-- The five integral tests are made before multiplying by the frame inverse. -/
def probe : Probe → Vec :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![1,0,1,0]]

def axis (b : Bool) (k : Probe) := backward b *ᵥ probe k

def constraint (s : Vertex) (k : Probe) : Prop :=
  ∀ i : Fin 4, 4-level s ≤ i.val → (basis s *ᵥ probe k) i = 0

instance (s : Vertex) (k : Probe) : Decidable (constraint s k) := by
  unfold constraint
  infer_instance

def table : Vertex → Probe → Bool :=
  ![![true,true,true,true,true],
    ![true,true,true,true,true],
    ![true,false,true,false,true],
    ![true,false,false,true,false],
    ![false,true,true,false,false],
    ![false,true,false,true,true],
    ![false,false,false,false,true],
    ![false,false,false,false,false]]

set_option maxHeartbeats 1500000 in
theorem tabulated (s : Vertex) (k : Probe) : constraint s k ↔ table s k = true := by
  fin_cases s <;> fin_cases k <;> decide +kernel

theorem choice (s t : Vertex) (h : ∀ k, table s k = table t k) :
    s=t ∨ (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by
  have g : ∀ s t : Vertex, (∀ k, table s k = table t k) →
      s=t ∨ (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by decide +kernel
  exact g s t h

theorem component (b : Bool) (s : Vertex) (i : Fin 4) (k : Probe) :
    coeff ((vertex b s).chart.rows i) (axis b k) = 2*((basis s *ᵥ probe k) i) := by
  change ((basis s * forward b) *ᵥ (backward b *ᵥ probe k)) i = _
  rw [Matrix.mulVec_mulVec,mul_assoc,(squareForward b).1,mul_smul_comm,mul_one,
      Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]

theorem possible (b : Bool) (s : Vertex) (k : Probe) :
    KSHeight.fixed (vertex b s) (axis b k) ↔ table s k = true := by
  rw [←tabulated]
  constructor
  · intro h i p
    have f : (vertex b s).free i = false := decide_eq_false (not_lt_of_ge p)
    have e := h i f
    rw [component] at e
    omega
  intro h i p
  have g : 4-level s ≤ i.val := by
    apply le_of_not_gt
    intro n
    have a : (vertex b s).free i = true := decide_eq_true n
    exact Bool.false_ne_true (p.symm.trans a)
  rw [component,h i g,mul_zero]

end
end KSHeight