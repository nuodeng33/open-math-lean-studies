import FirstPeakInteger
import SixthRatJetLiteral

/- Turn rational equations with one or more vanishing coordinates into
integer sparse certificates. The inserted 43rd digit is always evaluated
at one, leaving the original 42-digit interpretation unchanged. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
open MultiplicationBudget.BReflection.GeometricMass.Peak MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
noncomputable section
set_option maxHeartbeats 38000000
set_option maxRecDepth 72000
set_option exponentiation.threshold 2048

def zeroSlot (k : ℕ) : RP → RP
  | [] => []
  | (m,c)::p => if digit64 m k=0 then (m,c)::zeroSlot k p else zeroSlot k p

variable {K : Type} [Field K]

def extendOne (z : ℕ→K) (i : ℕ) := if i=42 then 1 else z i

theorem tail_one (z : ℕ→K) : ∀ (n i m : ℕ), i+n=42 →
    evalMKey (extendOne z) (n+1) i m = evalMKey z n i m
  | 0,i,m,h => by
    have k : i=42 := h
    simp [evalMKey,extendOne,k]
  | n+1,i,m,h => by
    change (extendOne z i)^(m%64)*evalMKey (extendOne z) (n+1) (i+1) (m/64)=
      z i^(m%64)*evalMKey z n (i+1) (m/64)
    rw [tail_one z n (i+1) _ (by omega)]
    simp [extendOne,show i≠42 by omega]

theorem zero_products_cons {z : ℕ→K} {P Q : IP} {t : List (IP × IP)}
    (sp : safe P=true) (sq : safe Q=true) (a : Integer.read z P=0)
    (b : zeroProduct z t) : zeroProduct z ((P,Q)::t) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|h
  · exact ⟨sp,sq,a⟩
  exact b _ h

theorem single_direction [CharZero K] {z : ℕ→K} (i : ℕ) (hi : i<42)
    {D : ℤ} (hd : D≠0) {t : List (IP × IP)} (h : zeroProduct (extendOne z) t)
    (e : collect 8 (blocks t)=[(64^i,D)]) : z i=0 := by
  have a := ideal _ h e
  have a' := (mul_eq_zero.mp a).resolve_left ((Int.cast_ne_zero (α:=K)).mpr hd)
  rw [←one_mul (64^i),evalMKey_single _ 1 (by decide) _ _ i (by omega),
    pow_one,Nat.zero_add,extendOne] at a'
  simpa [hi.ne] using a'

variable [Algebra ℚ K]

theorem zero_slot {z : ℕ→K} {k : ℕ} (hk : k<42) (h : z k=0) :
    ∀ p : RP, evalR 42 z (zeroSlot k p)=evalR 42 z p
  | [] => rfl
  | (m,c)::p => by
    rw [zeroSlot]
    split
    · rw [evalR,evalR,zero_slot hk h p]
    rename_i e
    have a := evalMKey_zero_high z 0 42 0 k m hk (Nat.pos_of_ne_zero e)
      (by rw [Nat.zero_add,h,pow_one])
    simp only [zero_slot hk h p,evalR,a,mul_zero,zero_add]

theorem read_promoted (z : ℕ→K) : ∀ p : RP,
    evalR 43 (extendOne z) p=evalR 42 z p
  | [] => rfl
  | (m,c)::p => by
    rw [evalR,evalR,tail_one z 42 0 m (by decide),read_promoted z p]

theorem clear_entry {z : ℕ→K} {p : RP} {P : IP} (k : ℚ) (h : evalR 42 z p=0)
    (c : scaleRat k p=Integer.rat P) : Integer.read (extendOne z) P=0 := by
  rw [←read_rat,←c,evalR_scale,read_promoted,h,mul_zero]

#print axioms zeroSlot
#print axioms extendOne
#print axioms tail_one
#print axioms zero_products_cons
#print axioms single_direction
#print axioms zero_slot
#print axioms read_promoted
#print axioms clear_entry

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
