import FirstPeakModel
import FirstRowSpecialize
import FirstPoleRed

/-! The original-field coordinates of each scaled input, and the rank
condition on the limiting row system when the whole input is bounded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare IsLocalRing Tail
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

def degree : Fin 11 → ℕ := ![2,3,4,6,7,4,8,8,12,10,11]
def coordinate := FreeRows.vec (rawRows sourceRows)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem weight (ρ : K) (w : RowInput K) (i : Fin 11) :
    FreeRows.vec (dilate ρ w) i=ρ^(degree i)*FreeRows.vec w i := by
  fin_cases i <;> rfl

def Compact (v : Valuation K Γ) (w : RowInput K) :=
  ∀ i, v (FreeRows.vec w i)≤1

theorem compact_iff (v : Valuation K Γ) (w : RowInput K) :
    Compact v w ↔ v w.a≤1 ∧ v w.b≤1 ∧ v w.d≤1 ∧ v w.f≤1 ∧ v w.g≤1 ∧
       v w.x≤1 ∧ v w.t≤1 ∧ v w.u≤1 ∧ v w.c≤1 ∧ v w.s≤1 ∧ v w.r≤1 := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10⟩
  · rintro ⟨a,b,d,f,g,x,t,u,c,s,r⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact d
    · exact f
    · exact g
    · exact x
    · exact t
    · exact u
    · exact c
    · exact s
    · exact r

theorem natural_vec {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (w : RowInput R) :
    FreeRows.vec (mapInput φ w)=φ ∘ FreeRows.vec w := by
  funext j
  fin_cases j <;> rfl

theorem vec_inj {R : Type} : Function.Injective (FreeRows.vec (A:=R)) :=
  fun _ _ e => congrArg FreeRows.input e

theorem vec_input {R : Type} (x : Fin 11 → R) (j : Fin 11) :
    FreeRows.vec (FreeRows.input x) j=x j := by fin_cases j <;> rfl

variable [CharZero K] [Algebra PencilField K]

theorem source_grade (σ : FirstEmb K) (ρ : K) (i : Fin 11) :
    FreeRows.vec (inputAt (original K σ) ρ) i=ρ^(degree i)*firstMap σ (coordinate i) := by
  have e : sendRaw (firstMap σ) sourceRows=originalRows (original K σ).val :=
    (rows_image σ).trans (actual_extract _).symm
  have id : origInput (original K σ).val=rawRows (sendRaw (firstMap σ) sourceRows) := by
    rw [e]
    rfl
  rw [inputAt,weight,id]
  fin_cases i <;> rfl

variable {A : ValuationSubring K}

omit [CharZero K] [Algebra PencilField K] in
theorem lower_weights (δ z : K) (hd : A.valuation δ=1)
    (hz : A.valuation z≤1) (n : ℕ) :
    red A (δ^n*z)=(red A δ)^n*red A z := by
  have hn : A.valuation (δ^n)≤1 := by rw [map_pow,hd,one_pow]
  rw [red_mul hn hz]
  let r : A := ⟨δ,A.mem_of_valuation_le_one δ hd.le⟩
  have e : red A (δ^n)=red A δ^n := by
    change red A ((r^n:A):K)=red A (r:K)^n
    rw [red_of,red_of,map_pow]
  rw [e]

#print axioms weight
#print axioms compact_iff
#print axioms natural_vec
#print axioms source_grade
#print axioms lower_weights
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
