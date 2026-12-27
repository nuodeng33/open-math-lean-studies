import FirstPeakPoleLayerObservation
import FirstPeakLayerApply

/-! Keep the measured odd direction and independent coefficients while shifting the three slots with fixed second-order terms. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer
variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ]

def shift (ρ : K) := ρ^2*(2*label K 30-label K 27)
def moved (ρ : K) (Y : K[X]) (w : RowInput K) (i : Fin 9) :=
  entries w (Y.coeff 29) i-
    shift ρ*(![(1/3:K),0,0,0,0,0,1/18,1/9,0] i)

def rates (z d b : K) : Fin 9 → K := ![d^2,b,d,d,z^4,d,d^2,d^2,d^2]
def Represents (ρ : K) (Y : K[X]) (w : RowInput K) (z d b : K) (x : Fin 9 → K) :=
  ∀ i, moved ρ Y w i=rates z d b i*x i

def code {A : Type} [CommRing A] (x : Fin 9 → A) (y : Fin 31 → A) (η : A) : ℕ → A
  | 0 => 1
  | 1 => x 0
  | 2 => x 1
  | 3 => x 2
  | 4 => x 3
  | 5 => x 4
  | 6 => x 5
  | 7 => x 6
  | 8 => x 7
  | 9 => 0
  | 10 => x 8
  | 11 => y 30
  | 12 => y 27
  | 13 => y 28
  | 14 => y 25
  | 15 => y 26
  | 16 => η
  | 17 => y 24
  | 18 => y 23
  | 19 => y 22
  | 20 => y 21
  | 21 => y 20
  | 22 => y 19
  | n+23 => if h : n<31 then y ⟨n,h⟩ else 0

theorem code_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : Fin 9 → A) (y : Fin 31 → A) (η : A) :
    φ ∘ code x y η=code (φ ∘ x) (φ ∘ y) (φ η) := by
  funext i
  match i with
  | 0 => exact map_one φ
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
    17 | 18 | 19 | 20 | 21 | 22 => rfl
  | 9 => exact map_zero φ
  | n+23 =>
    rw [Function.comp_apply,code,code]
    split
    · rfl
    exact map_zero _

variable {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}
    (h : Prepared A ρ Y w) (hc : CenteredAtZero A.valuation)
include h hc
theorem moved_small (i : Fin 9) : A.valuation (moved ρ Y w i)<1 := by
  have y : A.valuation (label K 30)≤1 := (label_bound hc _).le
  have n : A.valuation (label K 27)≤1 := (label_bound hc _).le
  have t : A.valuation (shift ρ)<1 := by
    rw [shift,two_mul]
    exact Six.small_times _ (by rw [map_pow];exact pow_lt_one₀ zero_le h.small (by decide))
      (A.valuation.map_sub_le (A.valuation.map_add_le y y) n)
  refine A.valuation.map_sub_lt (h.entries i) (Six.small_times _ t ?_)
  have u (k : ℕ) (ne : k≠0) : A.valuation (1/(k:K))≤1 := by
    have m := hc.integer_unit k ne
    rw [map_div₀,map_one,m,div_one]
  have z : A.valuation 0≤1 := by rw [map_zero];exact zero_le
  fin_cases i
  · simpa using u 3 (by decide)
  · exact z
  · exact z
  · exact z
  · exact z
  · exact z
  · simpa using u 18 (by decide)
  · simpa using u 9 (by decide)
  exact z

theorem odd_small : A.valuation (Y.coeff 29)<A.valuation ρ^3 := by
  have e : Y.coeff 29=ρ^3*(constants K 29*parameter K) := by
    rw [show Y.coeff 29=_ from h.target 29,GeometricMass.target,StagesB.scale,dst₁,
      show (29:Fin 31).val%2=1 by decide,pow_one]
    rfl
  rw [e,map_mul,map_pow,map_mul,unit_coeff hc,one_mul]
  exact mul_lt_of_lt_one_right (pow_pos (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr h.scale)) _) hc.small

#print axioms code_map
#print axioms moved_small
#print axioms odd_small
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
