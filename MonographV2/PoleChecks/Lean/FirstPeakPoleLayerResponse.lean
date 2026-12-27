import FirstPeakPoleLayerBounds
import FirstPeakPoleLayerConstraints

/-! Each integral correction has an exact lift at both prescribed scales. The error absorbs at least one vanishing factor. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
open PolarLayer.Calc
variable {A K F : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field K] [CharZero K] [Field F] [CharZero F]

def factorAt {B : Type} [CommRing B] (s t : Side) (u v : B) (i : Fin 16) :=
  u^cut s i*v^cut t i

noncomputable def launch (s t : Side) (u v : A) (x : ℕ → A) :=
  advance (degree s) (degree t) u v x

variable (s t : Side) (u v : A) (x : ℕ → A)
omit [IsDomain A] [Algebra ℚ A] in
theorem start (h : x 0=1) : launch s t u v x 0=u*v := by
  rw [launch,advance,h,show degree s 0=1 from rfl,show degree t 0=1 from rfl,
    pow_one,pow_one,mul_one]

variable (ψ : A →ₐ[ℚ] F) (both : Bool)
    (hu : ψ u=0) (hv : Place ψ both v) (h : x 0=1)
include hu hv h

theorem signal (i : Fin 16) :
    let w := launch s t u v x
    ∃ r : A, signedValue w i=w 0^oddOffset i*(factorAt s t u v i*r) ∧
      ψ r=value (ψ ∘ x) (filter s t both i) := by
  let a := cut s i
  let b := cut t i
  let r := lower (degree s) (degree t) u v x a b (windows i)
  let w := launch s t u v x
  have z : w 0=u*v := start s t u v x h
  have nu : ¬IsUnit (w 0) := by
    intro e
    have m := (e.map ψ).ne_zero
    rw [z,map_mul,hu,zero_mul] at m
    exact m rfl
  obtain ⟨q,e⟩ := approximate w nu i
  have k : value w (windows i)=factorAt s t u v i*r :=
    decompose _ _ _ _ _ _ _ _ (Weighted.bounded s i) (Weighted.bounded t i)
  have l : ψ r=value (ψ ∘ x) (filter s t both i) :=
    leading _ _ _ _ _ ψ a b true both hu hv _ (Weighted.bounded s i) (Weighted.bounded t i)
  have j : a<9 := maxCut s i
  have n : b<9 := maxCut t i
  have f : w 0^9=factorAt s t u v i*(u^(9-a)*v^(9-b)) := by
    change w 0^9=u^a*v^b*(u^(9-a)*v^(9-b))
    rw [z,mul_pow,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le j.le,Nat.add_sub_of_le n.le]
  refine ⟨r+u^(9-a)*v^(9-b)*q,?_,?_⟩
  · rw [e,k,f];ring
  rw [map_add,l,map_mul,map_mul,map_pow,hu,zero_pow (by omega),zero_mul,zero_mul,add_zero]

theorem response (ι : A →ₐ[ℚ] K) (c : K)
    (nz : ι (launch s t u v x 0)≠0) (no : ι (launch s t u v x 16)≠0)
    (p : regularInput (ι ∘ launch s t u v x) c)
    (n : regularInput (plug (ι ∘ launch s t u v x) (-ι (launch s t u v x 16))) c) :
    let w := ι ∘ launch s t u v x
    ∃ r : Fin 16 → A, (∀ i, ψ (r i)=value (ψ ∘ x) (filter s t both i)) ∧
      Constraints (fun i => factorAt s t (ι u) (ι v) i*ι (r i))
        c (c*(w 0*w 6)) (w 0*w 4) (w 0^2*w 10) := by
  choose r hr using signal s t u v x ψ both hu hv h
  refine ⟨r,fun i => (hr i).2,scaled _ _ _ nz no ?_ p n⟩
  intro i
  rw [←signed_map,(hr i).1,factorAt,factorAt,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow]
  rfl

#print axioms start
#print axioms signal
#print axioms response
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
