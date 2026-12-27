import SecondFiniteSwapCore

/-! Simultaneously swap disjoint adjacent coordinates in a radix-64 monomial.
The proof uses a single pass through the key and keeps the rational coefficient. -/
namespace MultiplicationBudget.BReflection.Semilinear.SwapDigits
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 500000

def width : List Bool → ℕ
  | [] => 0
  | false::s => width s + 1
  | true::s => width s + 2

def place : List Bool → ℕ → ℕ
  | [],_ => 0
  | false::s,m => m%64 + 64*place s (m/64)
  | true::s,m => m/64%64 + 64*(m%64 + 64*place s (m/64/64))

variable {A : Type} [Field A] (x y : ℕ → A)
def relation : List Bool → ℕ → Prop
  | [],_ => True
  | false::s,i => x i = y i ∧ relation s (i+1)
  | true::s,i => x i = y (i+1) ∧ x (i+1) = y i ∧ relation s (i+2)

private theorem low (a b : ℕ) : (a%64+64*b)%64 = a%64 := by omega
private theorem high (a b : ℕ) : (a%64+64*b)/64 = b := by omega

theorem monomial : ∀ (s : List Bool) (i m : ℕ), relation x y s i →
    evalMKey x (width s) i m = evalMKey y (width s) i (place s m)
  | [],_,_,_ => rfl
  | false::s,i,m,h => by
    rw [relation] at h
    rw [width,place,evalMKey,evalMKey,low,high,h.1,monomial s (i+1) (m/64) h.2]
  | true::s,i,m,h => by
    rw [relation] at h
    rw [width,place,evalMKey,evalMKey,evalMKey,evalMKey,low,high,low,high,h.1,h.2.1,
      monomial s (i+2) (m/64/64) h.2.2]
    exact mul_left_comm _ _ _

variable [Algebra ℚ A]
def rearrange (s : List Bool) (p : RP) := p.map (fun z => (place s z.1,z.2))

theorem evaluate (s : List Bool) (h : relation x y s 0) (p : RP) :
    evalR (width s) x p = evalR (width s) y (rearrange s p) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨m,c⟩
    change evalR _ _ ((m,c)::t) = evalR _ _ ((place s m,c)::rearrange s t)
    rw [evalR,evalR,monomial x y s 0 m h,ih]

def original : List Bool := [true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false]

theorem row (h : relation x y original 0) (p q r : RP)
    (e : p.Perm q) (d : rearrange original q = r) :
    evalR 41 x p = evalR 41 y r := by
  rw [QuarterRank.secondEvalR_perm 41 x e,← d]
  exact evaluate x y original h q

#print axioms monomial
#print axioms evaluate
#print axioms row
end
end MultiplicationBudget.BReflection.Semilinear.SwapDigits
