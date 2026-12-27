import FirstPeakOcticMidSupport
import FirstPeakOcticMidWeights
import FirstPeakOcticMidSection

/-! Allow arbitrary poles of the high coordinate or the divisor constant only in equations whose discarded monomials omit them. The leading product and the correction are kept exactly. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open MF25.ReflectionSixthPacket RatJet Source Source.Calc
open MultiplicationBudget.BReflection.TransferBase64

def absent (m j : ℕ) : Bool := Nat.beq ((m/64^j)%64) 0

def screened (j : ℕ) (p : RP) := p.all (fun a => absent a.1 j)

def replace {K : Type} [Zero K] (z : ℕ → K) (j : ℕ) : ℕ → K :=
  fun i => if i=j then 0 else z i

variable {K : Type} [Field K]
theorem unchanged_key (z : ℕ → K) : ∀ n i j m : ℕ, absent m j=true →
    evalMKey (replace z (i+j)) n i m=evalMKey z n i m
  | 0,_,_,_,_ => rfl
  | n+1,i,0,m,h => by
    have u : m%64=0 := by simpa [absent] using h
    have e (n k l : ℕ) (t : i<k) : evalMKey (replace z i) n k l=evalMKey z n k l := by
      induction n generalizing k l with
      | zero => rfl
      | succ n ih =>
        rw [evalMKey,evalMKey,ih _ _ (by omega),show replace z i k=z k from ite_eq_right t.ne']
    rw [Nat.add_zero,evalMKey,evalMKey,u,pow_zero,pow_zero,e _ _ _ (by omega)]
  | n+1,i,j+1,m,h => by
    have q : absent (m/64) j=true := by
      rw [absent,Nat.div_div_eq_div_mul,←pow_succ']
      exact h
    have w : replace z (i+(j+1)) i=z i := ite_eq_right (by omega)
    rw [evalMKey,evalMKey,w,show i+(j+1)=i+1+j by omega,unchanged_key z n (i+1) j (m/64) q]

variable [CharZero K]
theorem unchanged (z : ℕ → K) (j : ℕ) : ∀ p, screened j p=true →
    Calc.value (replace z j) p=Calc.value z p
  | [],_ => rfl
  | (m,c)::p,h => by
    rw [screened,List.all_cons,Bool.and_eq_true] at h
    have g := unchanged_key z 43 0 j m h.1
    rw [zero_add] at g
    rw [Calc.value,Calc.value,evalR,evalR,g]
    exact congrArg (_+·) (unchanged z j p h.2)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {d : Criterion} {F : Frame Γ} {z : ℕ → K}
structure FitExcept (F : Frame Γ) (v : Valuation K Γ) (z : ℕ → K)
    (d : Criterion) : Prop where
  allowed : ∀ j ∈ d.routes, F.cost j.2≤1
  letters : ∀ i, i≠5 → i≠7 → v (z i)≤F.cost (d.letters i)

omit [CharZero K] in
theorem FitExcept.omit_both (h : FitExcept F v z d) :
    Criterion.Fits F v (replace (replace z 7) 5) d := by
  refine ⟨h.allowed,?_⟩
  intro i
  by_cases i5 : i=5
  · rw [replace,ite_eq_left i5,map_zero]
    exact zero_le
  rw [replace,ite_eq_right i5,replace]
  split
  · rw [map_zero];exact zero_le
  exact h.letters i i5 (by assumption)

omit [CharZero K] in
theorem FitExcept.omit_u (h : FitExcept F v z d) (x : v (z 5)≤F.cost (d.letters 5)) :
    Criterion.Fits F v (replace z 7) d := by
  refine ⟨h.allowed,?_⟩
  intro i
  rw [replace]
  split
  · rw [map_zero];exact zero_le
  by_cases i5 : i=5
  · rw [i5];exact x
  exact h.letters i i5 (by assumption)

#print axioms unchanged_key
#print axioms unchanged
#print axioms FitExcept.omit_both
#print axioms FitExcept.omit_u
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Each tail is checked against the original equation, and every omitted monomial has strictly smaller value at its branch scale. The first and second high rows retain the linear multiple of u. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open MF25.ReflectionSixthPacket RatJet Source Source.Calc
structure Check (d : Criterion) (s : Index) (i : Fin 14) (b : Expr) (p : RP) : Prop where
  exactRow : Expr.agrees 0 (corrected i.val) (b+Expr.lit p)=true
  support : d.all s p=true

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {z : ℕ → K} {F : Frame Γ} {i : Fin 14}
    {d : Criterion} {s : Index} {b : Expr} {p : RP} {k : K}

structure SourceData (v : Valuation K Γ) (z : ℕ → K) : Prop where
  rational : ∀ r : ℚ, v (algebraMap ℚ K r)≤1
  zero : z 0^(0+1)=0
  link : HighInput z
  solution : ∀ i : Fin 11, (eqn i.val).read z=0

namespace Check
variable (w : Check d s i b p) (h : SourceData v z) (u : v k≤F.cost s)
include w h u

theorem error {y : ℕ → K} (g : Criterion.Fits F v y d) (e : Calc.value y p=Calc.value z p) :
    v (k*(b.read z+removed z i.val))<1 := by
  have t := Expr.eq_of_agrees z h.zero w.exactRow
  rw [zero_corrected h.link h.solution i,Expr.read_add] at t
  change -removed z i.val=b.read z+Calc.value z p at t
  have m := g.remainder h.rational s k u p w.support
  rw [e,show Calc.value z p= -(b.read z+removed z i.val) by linear_combination -t,
    mul_neg,v.map_neg] at m
  exact m

theorem low (a : screened 5 p=true) (c : screened 7 p=true) (g : FitExcept F v z d) :
    v (k*(b.read z+removed z i.val))<1 :=
  w.error h u g.omit_both ((unchanged _ 5 p a).trans (unchanged _ 7 p c))

theorem free (c : screened 7 p=true) (g : FitExcept F v z d)
    (x : v (z 5)≤F.cost (d.letters 5)) :
    v (k*(b.read z+removed z i.val))<1 :=
  w.error h u (g.omit_u x) (unchanged _ 7 p c)

#print axioms error
#print axioms low
#print axioms free
end Check
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
