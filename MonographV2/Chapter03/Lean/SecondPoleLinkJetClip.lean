import SecondPoleLinkJetHeads

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {E : Type} [Field E] [Algebra ℚ E]

/-- Extract the terms with a nonzero c slot and no unscaled shift or eta.
The identity below will check that the original seven low polynomials
have precisely the asserted coefficients in these positions. -/
def cLive (m : ℕ) : Bool :=
  decide (digit64 m 7≠0 ∧ digit64 m 8=0 ∧ digit64 m 9=0 ∧ digit64 m 20=0)

def cLayer (p : RP) := p.filter (fun e => cLive e.1)

omit [Algebra ℚ E] in
theorem key_same (x y : ℕ→E) (hx : ∀ j, j≠7 → x j=y j) :
    ∀ n i m : ℕ, (i≤7 → digit64 m (7-i)=0) → evalMKey x n i m=evalMKey y n i m
  | 0,_,_,_ => rfl
  | n+1,i,m,h => by
    have hh : x i^(m%64)=y i^(m%64) := by
      by_cases hi : i=7
      · subst i
        have hd : m%64=0 := h le_rfl
        rw [hd,pow_zero,pow_zero]
      rw [hx i hi]
    have he (hi : i+1≤7) : digit64 (m/64) (7-(i+1))=0 := by
      have hm := h (by omega)
      rw [show 7-i=7-(i+1)+1 by omega,digit64] at hm
      exact hm
    simp only [evalMKey,hh,key_same x y hx n (i+1) (m/64) he]

omit [Algebra ℚ E] in
theorem key_drop (x : ℕ→E) (m j : ℕ) (hj : j<41) (hx : x j=0) (hm : digit64 m j≠0) :
    evalMKey x 41 0 m=0 :=
  evalMKey_zero_high x 0 41 0 j m hj (Nat.pos_of_ne_zero hm) (by rw [zero_add,pow_one,hx])

theorem cLayer_eval (x y : ℕ→E) (hx : ∀ j, j≠7 → x j=y j)
    (h7 : y 7=0) (h8 : x 8=0) (h9 : x 9=0) (he : x 20=0) (p : RP) :
    evalR 41 x (cLayer p)=evalR 41 x p-evalR 41 y p := by
  induction p with
  | nil => rw [show cLayer []=[] from rfl,evalR,evalR,sub_zero]
  | cons h p ih =>
    obtain ⟨m,d⟩ := h
    have cons (z : ℕ→E) (t : RP) : evalR 41 z ((m,d)::t)=
        algebraMap ℚ E d*evalMKey z 41 0 m+evalR 41 z t := by rw [evalR]
    by_cases hm : cLive m=true
    · have hd : digit64 m 7≠0 := (of_decide_eq_true hm : digit64 m 7≠0 ∧
        digit64 m 8=0 ∧ digit64 m 9=0 ∧ digit64 m 20=0).1
      have hq : cLayer ((m,d)::p)=(m,d)::cLayer p := by
        unfold cLayer;rw [List.filter_cons,ite_eq_left hm]
      rw [hq,cons x (cLayer p),cons x p,cons y p,key_drop y m 7 (by decide) h7 hd,ih,mul_zero,zero_add,
        add_sub_assoc]
    have hz (j : ℕ) (hj : j<41) (hn : j≠7) (h : x j=0) (h' : digit64 m j≠0) :
        evalMKey x 41 0 m=evalMKey y 41 0 m := by
      rw [key_drop x m j hj h h',key_drop y m j hj ((hx _ hn).symm.trans h) h']
    have hs : evalMKey x 41 0 m=evalMKey y 41 0 m := by
      by_cases h₇ : digit64 m 7=0
      · exact key_same x y hx 41 0 m (fun _ => h₇)
      by_cases h₈ : digit64 m 8=0
      · by_cases h₉ : digit64 m 9=0
        · by_cases h₂ : digit64 m 20=0
          · exact (hm (decide_eq_true ⟨h₇,h₈,h₉,h₂⟩)).elim
          exact hz 20 (by decide) (by decide) he h₂
        exact hz 9 (by decide) (by decide) h9 h₉
      exact hz 8 (by decide) (by decide) h8 h₈
    have hq : cLayer ((m,d)::p)=cLayer p := by
      unfold cLayer;rw [List.filter_cons,ite_eq_right hm]
    rw [hq,ih,cons x p,cons y p,hs,add_sub_add_left_eq_sub]

def cFast (m : ℕ) : Bool :=
  decide (m / 64^7%64 ≠ 0 ∧ m / 64^8%64=0 ∧ m / 64^9%64=0 ∧ m / 64^20%64=0)

theorem c_digit_div (m j : ℕ) : digit64 m j=m / 64^j%64 := by
  induction j generalizing m with
  | zero => rw [digit64,pow_zero,Nat.div_one]
  | succ j ih => rw [digit64,ih,Nat.div_div_eq_div_mul,pow_succ']

def cFastLayer : RP→RP
  | [] => []
  | (m,a)::p => if cFast m then (m,a)::cFastLayer p else cFastLayer p

theorem c_layer_filter : ∀ p : RP, cLayer p=cFastLayer p
  | [] => rfl
  | (m,a)::p => by
    have h : cLayer ((m,a)::p)=if cLive m then (m,a)::cLayer p else cLayer p := by
      simp only [cLayer,List.filter_cons]
    rw [h,c_layer_filter p,cFastLayer,show cLive m=cFast m by simp only [cLive,c_digit_div,cFast]]

#print axioms cFastLayer

#print axioms cFast
#print axioms c_digit_div
#print axioms c_layer_filter

theorem cLayer_row (x y : ℕ→E) (hx : ∀ j, j≠7 → x j=y j)
    (h1 : x 7=1) (h7 : y 7=0) (h8 : x 8=0) (h9 : x 9=0) (he : x 20=0)
    (p q : RP) (h : evalR 41 x p=evalR 41 y p)
    (hc : cFastLayer p=mulTermRat (64^7) (-1) q) (hq : expsLeR 41 5 q=true) :
    evalR 41 x q=0 := by
  have H := cLayer_eval x y hx h7 h8 h9 he p
  have hf := evalMKey_single x 1 (by decide) 41 0 7 (by decide)
  simp only [one_mul,pow_one,zero_add,h1] at hf
  rw [c_layer_filter,hc,evalR_mulTerm 41 x (d1:=1) (d2:=5) (by decide) (by decide +kernel) _ q hq,
    hf,map_neg,map_one,h,sub_self] at H
  simpa using H

#print axioms cLive
#print axioms cLayer
#print axioms key_same
#print axioms key_drop
#print axioms cLayer_eval
#print axioms cLayer_row
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

local instance localRatJetHeads (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {E : Type} [Field E] [Algebra ℚ E]

def cPack : List (ℕ×ℕ)→RP
  | [] => []
  | h::p => cFastLayer (decodeRatTerms h.1 h.2) ++ cPack p

theorem c_pack_exact : ∀ p : List (ℕ×ℕ), cLayer (decodeRatChunks p)=cPack p
  | [] => rfl
  | h::p => by
    have hq : decodeRatChunks (h::p)=decodeRatTerms h.1 h.2++decodeRatChunks p := rfl
    rw [hq,cPack,←c_layer_filter,←c_pack_exact p]
    simp only [cLayer,List.filter_append]

theorem c_pack_apply (p : List (ℕ×ℕ)) (v q : RP) (he : v=decodeRatChunks p)
    (h : cPack p=mulTermRat (64^7) (-1) q) :
    cFastLayer v=mulTermRat (64^7) (-1) q := by
  rw [he,←c_layer_filter,c_pack_exact,h]

#print axioms cPack
#print axioms c_pack_exact
#print axioms c_pack_apply

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
