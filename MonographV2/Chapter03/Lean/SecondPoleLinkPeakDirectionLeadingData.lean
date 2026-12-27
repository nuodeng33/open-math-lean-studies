import SecondPoleLinkPeakDirectionSection
import SixthRatJetNaturality
import FirstPeakOddDirection31

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048

open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "φ" => algebraMap K (DualNumber K)
local notation "ε" => (DualNumber.eps : DualNumber K)

def coords (y : K) (v : RowInput K) : ℕ→K
  | 0 => v.d
  | 1 => v.x
  | 2 => v.f
  | 3 => v.t
  | 4 => v.u
  | 5 => v.s
  | 6 => v.c
  | 7 => y
  | 8 => v.b-algebraMap ℚ K (3/8)*y
  | 9 => v.g
  | 10 => v.r
  | _ => 0

def lift (y : K) (v : RowInput K) : ℕ→DualNumber K
  | 0 => ε
  | i+1 => φ (coords y v i)

theorem even_read (y : K) (v : RowInput K) (j : ℕ) (hj : j<42) :
    (ld j 0).read (lift y v)=φ (coords y v j) := by
  change value _ (atom _ _)=_
  rw [value_atom _ hj (by decide),pow_zero,one_mul]
  rfl

theorem odd_read (y : K) (v : RowInput K) (j : ℕ) (hj : j<42) :
    (ld j 1).read (lift y v)=ε*φ (coords y v j) := by
  change value _ (atom _ _)=_
  rw [value_atom _ hj (by decide),pow_one]
  rfl

theorem twisted (y : K) (v : RowInput K) (ha : v.a=1) :
    data (lift y v)=Tenth.twist (mapInput (rat φ) v) ε := by
  have em := even_read y v
  have om := odd_read y v
  apply rowInput_ext
  · change (1:DualNumber K)=φ v.a
    rw [ha,map_one]
  · change b.read (lift y v)=ε*φ v.b
    rw [b,Expr.read_add,Expr.read_mul,num_read,w,om 8 (by decide),om 7 (by decide)]
    rw [coords,coords,map_sub,map_mul,show φ (algebraMap ℚ K (3/8))=algebraMap ℚ (DualNumber K) (3/8)
      from (rat φ).commutes (3/8)]
    ring
  · exact em 0 (by decide)
  · exact em 2 (by decide)
  · exact om 9 (by decide)
  · exact em 1 (by decide)
  · exact em 3 (by decide)
  · exact em 4 (by decide)
  · exact em 6 (by decide)
  · exact em 5 (by decide)
  · exact om 10 (by decide)

theorem labels_match (y : K) (v : RowInput K) :
    target (lift y v)=Direction.labels (φ ∘ Direction.single y) ε := by
  funext j
  rw [target,proposal,coeff_read,w,odd_read _ _ 7 (by decide),Direction.labels,
    Function.comp_apply,Direction.single]
  by_cases hj : j.val=29
  · simp [hj,coords]
  simp [hj]

theorem lifted_witness {y : K} {v : RowInput K} (h : Tenth.Witness y v) (ha : v.a=1) :
    rows (NormalB.target (target (lift y v))) (data (lift y v))=0 := by
  rw [twisted y v ha,labels_match]
  exact h

omit [CharZero K] in
theorem read_direction {a : K} (i : Fin 11) (h : ε^order i*φ a=0) : a=0 := by
  have k : order i=0 ∨ order i=1 := by unfold order;split <;> simp
  rcases k with k|k
  · rw [k,pow_zero,one_mul] at h
    exact congrArg TrivSqZeroExt.fst h
  rw [k,pow_one] at h
  have b := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,zero_mul,zero_add,one_mul] at b
  exact b

theorem live_coordinates {y : K} {v : RowInput K}
    (n : y≠0 ∨ v.b≠0 ∨ v.g≠0) :
    coords y v 7≠0 ∨ coords y v 8≠0 ∨ coords y v 9≠0 := by
  by_cases e : y=0
  · rw [coords,coords,coords,e,mul_zero,sub_zero]
    rwa [e] at n
  exact .inl e

#print axioms coords
#print axioms lift
#print axioms even_read
#print axioms odd_read
#print axioms twisted
#print axioms labels_match
#print axioms lifted_witness
#print axioms read_direction
#print axioms live_coordinates
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
