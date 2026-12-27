import FirstPeakPoleLayerRectangle
import FirstPeakPoleLayerConstraints

/-! Endpoint support checks at the three weights. A pair of these checks controls every intermediate scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
open PolarLayer.Calc

inductive Side where
  | outer
  | meeting
  | inner
  deriving DecidableEq

def degree : Side → ℕ → ℕ
  | _, 0 => 1
  | .outer,_ => 0
  | .meeting,1 | .meeting,7 | .meeting,8 | .meeting,10 => 2
  | .meeting,2 => 3
  | .meeting,3 | .meeting,4 | .meeting,6 => 1
  | .inner,1 | .inner,7 | .inner,8 | .inner,10 => 6
  | .inner,2 | .inner,3 | .inner,4 | .inner,6 => 3
  | _,_ => 0

def level : Side → ℕ
  | .outer => 1
  | .meeting => 2
  | .inner => 4

def cut (s : Side) : Fin 16 → ℕ :=
  let n := level s
  let b := min (3*n) 6
  ![4,2*n,b,2*n,n,2*n,2*n,2*n,b,4,b,2*n,2*n,b,2*n,n]

theorem maxCut (s : Side) (i : Fin 16) : cut s i<9 := by
  cases s <;> fin_cases i <;> decide

set_option maxHeartbeats 58000000 in
theorem bounded (s : Side) (i : Fin 16) : valid (degree s) (cut s i) (windows i)=true := by
  cases s <;> fin_cases i <;> decide +kernel

def filter (s t : Side) (both : Bool) (i : Fin 16) :=
  face (degree s) (degree t) (cut s i) (cut t i) true both (windows i)

def clear (p : RP) := p.map fun j => (j.1/64*64,j.2)

variable {A : Type} [CommRing A] (v : ℕ → A)
def adjust (j : ℕ) : A := if j=0 then 0 else v j

theorem higher : ∀ n j m : ℕ, 1≤j → evalMKey (adjust v) n j m=evalMKey v n j m
  | 0,_,_,_ => rfl
  | n+1,j,m,_ => by
    rw [evalMKey,evalMKey,adjust,ite_eq_right (by omega),higher n _ _ (by omega)]

theorem clean [Algebra ℚ A] (unit : v 0=1) :
    ∀ p : RP, value v p=value (adjust v) (clear p)
  | [] => rfl
  | (m,c)::p => by
    have e := clean unit p
    have q : evalMKey (adjust v) 43 0 (m/64*64)=evalMKey v 43 0 m := by
      change adjust v 0^(m/64*64%64)*evalMKey (adjust v) 42 1 (m/64*64/64)=
        v 0^(m%64)*evalMKey v 42 1 (m/64)
      rw [unit,one_pow,Nat.mul_mod_left,pow_zero,
        Nat.mul_div_cancel _ (by decide : 0<64),higher v 42 1 _ le_rfl]
    unfold value clear at e ⊢
    rw [List.map_cons,evalR,evalR,q,e]

#print axioms maxCut
#print axioms bounded
#print axioms clean
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
