import SixthPacketGeneric
import NormalB.Labels
import Mathlib.Tactic.FinCases

/-! Algebraic independence of the actual six leading labels. Clearing
the common odd denominator and specializing it to one gives a polynomial
left inverse. -/
namespace MF25.ReflectionSixthPacket.Labels
open MvPolynomial RatJet.Sixth MultiplicationBudget
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
variable {K : Type} [Field K] [CharZero K]

def index : Fin 6 → Fin 31 := ![30,27,28,25,26,24]

def ratios (v : NormalB.Labels K) : NormalB.Labels K :=
  fun i => if i.val%2=0 then v i else v i/v 29

def six (m : NormalB.Labels K) (j : ℕ) : K :=
  match j with
  | 10 => m 30
  | 11 => m 27
  | 12 => m 28
  | 14 => m 25
  | 15 => m 26
  | 16 => m 24
  | _ => 0

def inverseLabels (j : Fin 31) : MvPolynomial (Fin 6) ℚ :=
  match j.val with
  | 30 => X 0
  | 27 => X 1
  | 28 => X 2
  | 25 => X 3
  | 26 => X 4
  | 24 => X 5
  | _ => 1

def numerator (j : Fin 6) : MvPolynomial (Fin 31) ℚ :=
  if (index j).val%2=0 then X 29*X (index j) else X (index j)

omit [CharZero K] in
theorem read_six (m : NormalB.Labels K) (j : Fin 6) : six m (pos j)=m (index j) := by
  fin_cases j <;> rfl

theorem read_numerator (v : NormalB.Labels K) (hv : v 29≠0) (j : Fin 6) :
    aeval v (numerator j)=v 29*(six (ratios v) ∘ pos) j := by
  rw [Function.comp_apply,read_six,numerator,ratios]
  split_ifs
  · rw [map_mul,aeval_X,aeval_X]
  · rw [aeval_X,mul_div_cancel₀ _ hv]

theorem recover_numerator (j : Fin 6) : aeval inverseLabels (numerator j)=X j := by
  have e : inverseLabels (index j)=X j := by fin_cases j <;> rfl
  have z : inverseLabels 29=1 := rfl
  rw [numerator]
  split_ifs
  · rw [map_mul,aeval_X,aeval_X,e,z,one_mul]
  · rw [aeval_X,e]

theorem clear (v : NormalB.Labels K) (hv : v 29≠0) (p : MvPolynomial (Fin 6) ℚ) :
    ∃ n : ℕ, ∃ q : MvPolynomial (Fin 31) ℚ,
      aeval v q=v 29^n*aeval (six (ratios v) ∘ pos) p ∧ aeval inverseLabels q=p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,C c,by rw [pow_zero,one_mul,aeval_C,aeval_C],aeval_C _ _⟩
  | add p q ep eq =>
    obtain ⟨m,f,af,bf⟩ := ep
    obtain ⟨n,g,ag,bg⟩ := eq
    refine ⟨m+n,X 29^n*f+X 29^m*g,?_,?_⟩
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,af,ag,map_add,pow_add]
      ring
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,bf,bg,show inverseLabels 29=1 from rfl,
        one_pow,one_pow,one_mul,one_mul]
  | mul_X p j ep =>
    obtain ⟨m,f,af,bf⟩ := ep
    refine ⟨m+1,f*numerator j,?_,?_⟩
    · rw [map_mul,af,read_numerator v hv,map_mul,aeval_X,pow_succ]
      ring
    · rw [map_mul,bf,recover_numerator]

theorem independent {v : NormalB.Labels K} (hv : AlgebraicIndependent ℚ v) :
    AlgebraicIndependent ℚ (six (ratios v) ∘ pos) := by
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨_,q,hq,r⟩ := clear v (hv.ne_zero 29) p
  rw [hp,mul_zero] at hq
  rw [←r,hv.eq_zero_of_aeval_eq_zero q hq,map_zero]

#print axioms read_numerator
#print axioms clear
#print axioms independent
end
end MF25.ReflectionSixthPacket.Labels
