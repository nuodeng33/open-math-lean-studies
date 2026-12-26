module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! An explicit six-product real coefficient chart. The locations of the
nonzero parameters follow equation (4.14) of Jarlebring and Lorentzon.
The output term indexed 29 is held fixed for the square Jacobian minor. -/
namespace MultiplicationBudget.Chart

/-- Arithmetic of a value and one first variation. -/
structure Jet (K : Type*) where
  val : K
  slope : K
  deriving DecidableEq

instance {K} [One K] [Zero K] : One (Jet K) := ⟨⟨1,0⟩⟩
instance {K} [Add K] : Add (Jet K) := ⟨fun a b => ⟨a.val+b.val,a.slope+b.slope⟩⟩
instance {K} [Add K] [Mul K] : Mul (Jet K) :=
  ⟨fun a b => ⟨a.val*b.val,a.val*b.slope+a.slope*b.val⟩⟩

/-- Scalar evaluation; using a first-order jet in place of a scalar evaluates
the exact directional derivative by the product rule. -/
def circuit {K : Type*} [One K] [Add K] [Mul K] (p : Fin 34 → K) (x : K) : K :=
  let x2 := x*x
  let q4 := (x2 + p 0*x)*x2
  let q8 := (q4 + p 1*x + p 2*x2)*(q4 + p 3*x + p 4*x2)
  let q12 := (q8 + p 5*x + p 6*x2 + p 7*q4)*(q4 + p 8*x + p 9*x2)
  let q20 := (q12 + p 10*x + p 11*x2 + p 12*q4 + p 13*q8)*(q8 + p 14*x + p 15*x2 + p 16*q4)
  let q32 := (q20 + p 17*x + p 18*x2 + p 19*q4 + p 20*q8 + p 21*q12)*
     (q12 + p 22*x + p 23*x2 + p 24*q4 + p 25*q8)
  p 26 + p 27*x + p 28*x2 + p 29*q4 + p 30*q8 + p 31*q12 + p 32*q20 + p 33*q32

theorem circuit_map {R S : Type*} [One R] [Add R] [Mul R] [One S] [Add S] [Mul S]
    (φ : R → S) (add : ∀ a b, φ (a+b) = φ a + φ b)
    (mul : ∀ a b, φ (a*b) = φ a * φ b) (p : Fin 34 → R) (x : R) :
    φ (circuit p x) = circuit (φ ∘ p) (φ x) := by
  simp only [circuit, add, mul, Function.comp_apply]

def point : Fin 34 → ℕ :=
  ![3,4,5,8,3,6,8,8,5,2,5,7,5,8,1,7,5,6,4,2,1,6,5,4,2,6,2,6,4,5,6,1,6,5]

def active (j : Fin 33) : Fin 34 :=
  if h : j.val < 29 then ⟨j.val,by omega⟩ else ⟨j.val+1,by omega⟩

def paramJet (K : Type*) [Semiring K] (j : Fin 33) (i : Fin 34) : Jet K :=
  ⟨(point i : K), if i = active j then 1 else 0⟩

def sampleJac (K : Type*) [Semiring K] : Matrix (Fin 33) (Fin 33) K := fun i j =>
  (circuit (paramJet K j) ⟨(i.val : K),0⟩).slope

def mapJet {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) (a : Jet K) : Jet L :=
  ⟨φ a.val, φ a.slope⟩

theorem sampleJac_map {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) :
    φ.mapMatrix (sampleJac K) = sampleJac L := by
  ext i j
  have e := circuit_map (mapJet φ)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      exact ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul φ _ _,?_⟩
      change φ (a.val*b.slope + a.slope*b.val) = φ a.val * φ b.slope + φ a.slope * φ b.val
      simp)
    (paramJet K j) (⟨(i.val : K),0⟩ : Jet K)
  have par : mapJet φ ∘ paramJet K j = paramJet L j := by
    funext k
    by_cases h : k = active j <;> simp [mapJet, paramJet,h,Function.comp_apply]
  rw [par] at e
  simpa [sampleJac,mapJet] using congrArg Jet.slope e

end MultiplicationBudget.Chart
