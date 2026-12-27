import FirstPeakSixJet

/-! An odd direction for both integral and reciprocal quotient parameters. The two auxiliary quotient coordinates are absent. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Dilation
variable {R S : Type} [CommRing R] [CommRing S]

def labels (y : Fin 31 → R) (o : R) : Fin 31 → R :=
  fun i => if i.val%2=0 then y i else o*y i

def vary (w : RowInput R) (o : R) : RowInput R :=
  ⟨w.a,o*w.b,w.d,w.f,o*w.g,0,w.t,0,w.c,w.s,o*w.r⟩

variable [Algebra ℚ R] [Algebra ℚ S]

def piece (polar : Bool) (Y : R[X]) (w : RowInput R) (a p : R) (i : Fin 11) :=
  if polar then equations Y w a p i else
    if i.val≤1 then (1-a)*equations Y w 0 p i-equations Y w 1 p i else
      if 4 ≤ i.val then equations Y w 0 p i else 0

def family (polar : Bool) (y : Fin 31 → R) (w : RowInput R) (a p o : R) (i : Fin 11) :=
  piece polar (NormalB.target (labels y o)) (vary w o) a (o*p) i

theorem vary_map (φ : R →ₐ[ℚ] S) (w : RowInput R) (o : R) :
    mapInput φ (vary w o)=vary (mapInput φ w) (φ o) := by simp [mapInput,vary]

theorem labels_map (φ : R →ₐ[ℚ] S) (y : Fin 31 → R) (o : R) :
    (NormalB.target (labels y o)).map φ.toRingHom=NormalB.target (labels (φ ∘ y) (φ o)) := by
  rw [NormalB.target_map]
  apply congrArg NormalB.target
  funext i
  by_cases e : i.val%2=0 <;> simp [labels,e]

theorem family_map [Nontrivial R] (φ : R →ₐ[ℚ] S) (polar : Bool) (y : Fin 31 → R)
    (w : RowInput R) (a p o : R) (i : Fin 11) :
    family polar (φ ∘ y) (mapInput φ w) (φ a) (φ p) (φ o) i=φ (family polar y w a p o i) := by
  unfold family piece
  rw [←labels_map,←vary_map,←map_mul]
  have h := NormalB.target_top (labels y o)
  have f (e : R) := equations_map φ h (vary w o) e (o*p) i
  have u := f 0
  have v := f 1
  rw [map_zero] at u
  rw [map_one] at v
  rw [f a,u,v]
  simp only [apply_ite φ,map_zero,map_sub,map_mul,map_one]

variable {K : Type} [Field K]

theorem opposite_target (y : Fin 31 → K) (o : K) :
    scale (-1) 32 (NormalB.target (labels y o))=NormalB.target (labels y (-o)) := by
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have e : ∀ i : Fin 31,
      (scale (-1) 32 (NormalB.target (labels y o))).coeff i.val=labels y (-o) i := by
    intro i
    rw [exact_slot n 32 i.val (by omega),Source.coefficients]
    unfold labels
    by_cases ei : i.val%2=0
    · rw [ite_eq_left ei,ite_eq_left ei,show 32-i.val=2*((32-i.val)/2) by omega,pow_mul]
      simp
    rw [ite_eq_right ei,ite_eq_right ei,show 32-i.val=1+2*((31-i.val)/2) by omega,pow_add,pow_mul]
    simp
  rw [←NormalB.centered_series (centered n (NormalB.target_top (labels y o)) (by decide))]
  exact congrArg NormalB.target (funext e)

theorem signed [CharZero K] (polar : Bool) (y : Fin 31 → K) (w : RowInput K)
    (a p o : K) (i : Fin 11) :
    family polar y w a p (-o) i=sign i*family polar y w a p o i := by
  have f (e : K) := sign_equations (NormalB.target_top (labels y o)) (vary w o) e (o*p) i
  have b : scaledInputs (-1) (vary w o)=vary w (-o) := by norm_num [scaledInputs,vary]
  unfold family piece
  rw [neg_mul,←b,←opposite_target]
  simp only [f]
  split_ifs <;> ring

#print axioms family_map
#print axioms opposite_target
#print axioms signed
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
