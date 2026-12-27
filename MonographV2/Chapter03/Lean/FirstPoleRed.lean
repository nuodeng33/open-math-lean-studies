import FirstPoleHigher
import QuarterRankGeometry
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The 31 constant labels remain algebraically independent in the
residue field of the actual valuation ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {V : ValuationSubring K}

open scoped Classical in
def red (V : ValuationSubring K) (z : K) : ResidueField V :=
  if h : z∈V then residue V ⟨z,h⟩ else 0

theorem red_of (x : V) : red V (x:K)=residue V x := by
  rw [red,dite_eq_left x.property]

theorem red_zero (V : ValuationSubring K) : red V 0=0 := by
  exact (red_of (0:V)).trans (map_zero _)

theorem red_one (V : ValuationSubring K) : red V 1=1 := by
  exact (red_of (1:V)).trans (map_one _)

theorem red_add {x y : K} (hx : V.valuation x≤1) (hy : V.valuation y≤1) :
    red V (x+y) = red V x+red V y := by
  let a : V := ⟨x,V.mem_of_valuation_le_one x hx⟩
  let b : V := ⟨y,V.mem_of_valuation_le_one y hy⟩
  change red V ((a+b:V):K) = red V (a:K)+red V (b:K)
  rw [red_of,red_of,red_of,map_add]

theorem red_sub {x y : K} (hx : V.valuation x≤1) (hy : V.valuation y≤1) :
    red V (x-y) = red V x-red V y := by
  let a : V := ⟨x,V.mem_of_valuation_le_one x hx⟩
  let b : V := ⟨y,V.mem_of_valuation_le_one y hy⟩
  change red V ((a-b:V):K) = red V (a:K)-red V (b:K)
  rw [red_of,red_of,red_of,map_sub]

theorem red_mul {x y : K} (hx : V.valuation x≤1) (hy : V.valuation y≤1) :
    red V (x*y) = red V x*red V y := by
  let a : V := ⟨x,V.mem_of_valuation_le_one x hx⟩
  let b : V := ⟨y,V.mem_of_valuation_le_one y hy⟩
  change red V ((a*b:V):K) = red V (a:K)*red V (b:K)
  rw [red_of,red_of,red_of,map_mul]

theorem red_vanish {x : K} (hx : V.valuation x≤1) :
    red V x=0 ↔ V.valuation x<1 := by
  let a : V := ⟨x,V.mem_of_valuation_le_one x hx⟩
  change red V (a:K)=0 ↔ V.valuation (a:K)<1
  rw [red_of,residue_eq_zero_iff,V.valuation_lt_one_iff]

theorem red_congr {x y : K} (hx : V.valuation x≤1) (hy : V.valuation y≤1) :
    red V x=red V y ↔ V.valuation (x-y)<1 := by
  rw [←red_vanish (V.valuation.map_sub_le hx hy),red_sub hx hy,sub_eq_zero]

variable [Algebra PencilField K]

def residueConstants (hc : CenteredAtZero V.valuation) : L 31 →+* ResidueField V :=
  let φ : L 31 →+* K := (baseMap K).comp Polynomial.C
  (residue V).comp (φ.codRestrict V fun a => V.mem_of_valuation_le_one _ (hc.bound (C a)))

theorem residual_charZero (hc : CenteredAtZero V.valuation) : CharZero (ResidueField V) := by
  let := (residueConstants hc).toAlgebra
  exact charZero_of_injective_algebraMap (residueConstants hc).injective

theorem residual_labels [CharZero (ResidueField V)] (hc : CenteredAtZero V.valuation) :
    AlgebraicIndependent ℚ (fun j : Fin 31 => red V (constants K j)) := by
  have h : (fun j : Fin 31 => red V (constants K j)) = residueConstants hc ∘ vars 31 := by
    funext j
    let a : V := ⟨constants K j,V.mem_of_valuation_le_one _ (hc.bound (C (vars 31 j)))⟩
    exact red_of a
  rw [h]
  exact (labels_independent (MvPolynomial.X : Fin 31 → P 31)
    (MvPolynomial.algebraicIndependent_X _ ℚ)).map'
      (f:=rat (residueConstants hc)) (residueConstants hc).injective

#print axioms red_congr
#print axioms residual_charZero
#print axioms residual_labels
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
