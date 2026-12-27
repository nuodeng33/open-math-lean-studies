import Mathlib.Algebra.Algebra.Rat
import SixthRatJetLiteral
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Kernel-checked row operations on the two initial systems.
A constant pivot is a unit in every rational algebra, even when
the coefficient algebra has nilpotents. -/
namespace MF25.ReflectionSixthPacket.RatJet.Sixth
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000
variable {A : Type} [CommRing A] [Algebra ℚ A]

def delta (j : ℕ) (sol : RP) := mergeRat [(64^j,1)] (negRat sol)
abbrev Factors := List (RP × RP)
def corrections : Factors → RP
  | [] => []
  | (p,q)::xs => mergeRat (mulRat p q) (corrections xs)
def valid : Factors → Bool
  | [] => true
  | (p,q)::xs => expsLeR 42 16 p && expsLeR 42 16 q && valid xs
def solved (x : ℕ → A) : Factors → Prop
  | [] => True
  | (p,_)::xs => evalR 42 x p=0 ∧ solved x xs

theorem delta_eval (j : ℕ) (hj : j<42) (sol : RP) (x : ℕ → A) :
    evalR 42 x (delta j sol)=x j-evalR 42 x sol := by
  have h := evalMKey_single x 1 (by decide) 42 0 j hj
  simp only [one_mul,pow_one,zero_add] at h
  rw [delta,evalR_merge,evalR_literal x 42 (64^j) 1 (x j) h,evalR_neg,map_one,one_mul,sub_eq_add_neg]

theorem correction_zero (x : ℕ → A) : ∀ t : Factors, valid t=true → solved x t →
    evalR 42 x (corrections t)=0
  | [],_,_ => rfl
  | (p,q)::xs,h,he => by
    simp only [valid,Bool.and_eq_true] at h
    rw [solved] at he
    rw [corrections,evalR_merge,evalR_mul 42 x (d1:=16) (d2:=16) (by decide) _ _ h.1.1 h.1.2,
      he.1,correction_zero x xs h.2 he.2,zero_mul,zero_add]

def reductionCheck (old new : RP) (t : Factors) :=
  valid t && decide (old = mergeRat new (corrections t))

theorem reduction (x : ℕ → A) (old new : RP) (t : Factors)
    (hc : reductionCheck old new t=true) (he : solved x t) :
    evalR 42 x old=evalR 42 x new := by
  simp only [reductionCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [hc.2,evalR_merge,correction_zero x t hc.1 he,add_zero]

theorem pivot (x : ℕ → A) (old : RP) (c : ℚ) (j : ℕ) (sol : RP) (t : Factors)
    (hn : c≠0) (hc : reductionCheck old (scaleRat c (delta j sol)) t=true)
    (he : solved x t) :
    evalR 42 x old=0 ↔ evalR 42 x (delta j sol)=0 := by
  have hu := (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ A)
  rw [reduction x _ _ _ hc he,evalR_scale,hu.mul_right_eq_zero]

#print axioms delta_eval
#print axioms correction_zero
#print axioms reduction
#print axioms pivot
end
end MF25.ReflectionSixthPacket.RatJet.Sixth

/-! A syntax for the two small eliminated pairs. Evaluation checks
both packed exponents before every multiplication. -/
namespace MF25.ReflectionSixthPacket.RatJet.Sixth
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

inductive Form
  | input (j : ℕ)
  | add (p q : Form)
  | scale (c : ℚ) (p : Form)
  | mul (p q : Form)

namespace Form

def poly : Form → RP
  | .input j => [(64^j,1)]
  | .add p q => mergeRat p.poly q.poly
  | .scale c p => scaleRat c p.poly
  | .mul p q => mulRat p.poly q.poly

def valid : Form → Bool
  | .input j => j < 42
  | .add p q => p.valid && q.valid
  | .scale _ p => p.valid
  | .mul p q => p.valid && q.valid && expsLeR 42 16 p.poly && expsLeR 42 16 q.poly

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def eval (x : ℕ → A) : Form → A
  | .input j => x j
  | .add p q => p.eval x + q.eval x
  | .scale c p => algebraMap ℚ A c * p.eval x
  | .mul p q => p.eval x * q.eval x

theorem correct (x : ℕ → A) : ∀ p : Form, p.valid=true → evalR 42 x p.poly = p.eval x
  | .input j,h => by
    simp only [valid,decide_eq_true_eq] at h
    have e := evalMKey_single x 1 (by decide) 42 0 j h
    simp only [one_mul,pow_one,zero_add] at e
    rw [poly,eval,evalR_literal x 42 (64^j) 1 (x j) e,map_one,one_mul]
  | .add p q,h => by
    simp only [valid,Bool.and_eq_true] at h
    rw [poly,eval,evalR_merge,correct x p h.1,correct x q h.2]
  | .scale c p,h => by
    rw [valid] at h
    rw [poly,eval,evalR_scale,correct x p h]
  | .mul p q,h => by
    simp only [valid,Bool.and_eq_true] at h
    rw [poly,eval,evalR_mul 42 x (d1:=16) (d2:=16) (by decide) _ _ h.1.2 h.2,
      correct x p h.1.1.1,correct x q h.1.1.2]

theorem literal (x : ℕ → A) (p : Form) (r : RP) (h : p.valid=true ∧ p.poly=r) :
    evalR 42 x r = p.eval x := by rw [←h.2,correct x p h.1]

#print axioms correct
#print axioms literal
end Form
end
end MF25.ReflectionSixthPacket.RatJet.Sixth

/-! Nonvanishing can be detected before substituting the independent
labels. The proof takes place over the polynomial ring in those labels. -/
namespace MF25.ReflectionSixthPacket.RatJet.Sixth.Form
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

theorem map_eval (f : A →ₐ[ℚ] B) (x : ℕ → A) (p : Form) :
    f (p.eval x) = p.eval (f ∘ x) := by
  induction p with
  | input j => rfl
  | add p q hp hq => rw [eval,eval,map_add,hp,hq]
  | mul p q hp hq => rw [eval,eval,map_mul,hp,hq]
  | scale c p hp => rw [eval,eval,map_mul,f.commutes,hp]

theorem eval_congr (p : Form) (x y : ℕ → A) (h : ∀ j, x j=y j) :
    p.eval x=p.eval y := by rw [funext h]

end

variable {E : Type} [Field E] [Algebra ℚ E] {ι : Type}

theorem independent_nonzero (z : ι → E) (hz : AlgebraicIndependent ℚ z)
    (x : ℕ → MvPolynomial ι ℚ) (a : ι → ℚ) (p : Form)
    (htest : p.eval ((MvPolynomial.aeval a) ∘ x) ≠ 0) :
    p.eval ((MvPolynomial.aeval z) ∘ x) ≠ 0 := by
  rw [←map_eval] at htest ⊢
  intro h
  exact htest (by rw [algebraicIndependent_iff.mp hz _ h,map_zero])

#print axioms map_eval
#print axioms independent_nonzero
end
end MF25.ReflectionSixthPacket.RatJet.Sixth.Form

/-! The six labels y,n,m,v,z,i. The first chart sets (e,w) to
rational multiples of (8n−7y)/24. In the deep chart the solved
expression for V does not involve either e or w. -/
namespace MF25.ReflectionSixthPacket.RatJet.Sixth
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 19000

def pos (i : Fin 6) : ℕ := if i.val < 3 then 10+i.val else 11+i.val

def fill {A : Type} [CommRing A] [Algebra ℚ A]
    (u v : ℚ) (y : Fin 6 → A) (j : ℕ) : A :=
  if j=5 then algebraMap ℚ A (u/24)*(8*y 1-7*y 0)
  else if j=13 then algebraMap ℚ A (v/24)*(8*y 1-7*y 0)
  else if j=10 then y 0
  else if j=11 then y 1
  else if j=12 then y 2
  else if j=14 then y 3
  else if j=15 then y 4
  else if j=16 then y 5
  else 0

theorem map_fill {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : ℚ) (y : Fin 6 → A) :
    f ∘ fill u v y = fill u v (f ∘ y) := by
  funext j
  simp only [Function.comp_apply,fill]
  split_ifs <;> simp [f.commutes,map_ofNat]

def testLabel (i : Fin 6) : ℚ := if i.val=5 then 1 else 0

variable {E : Type} [Field E] [CharZero E]

theorem label_nonzero (u v : ℚ) (p : Form)
    (htest : p.eval (fill 0 0 testLabel)≠0)
    (x : ℕ → E) (hx : AlgebraicIndependent ℚ (x ∘ pos)) :
    p.eval (fill u v (x ∘ pos)) ≠ 0 := by
  let X : Fin 6 → MvPolynomial (Fin 6) ℚ := MvPolynomial.X
  have source : (MvPolynomial.aeval (x ∘ pos)) ∘ X = x ∘ pos :=
    funext (fun _ => MvPolynomial.aeval_X _ _)
  have target : (MvPolynomial.aeval testLabel) ∘ X = testLabel :=
    funext (fun _ => MvPolynomial.aeval_X _ _)
  have same : fill u v testLabel = fill 0 0 testLabel := by
    funext j
    norm_num [fill,testLabel]
  have h : p.eval ((MvPolynomial.aeval testLabel) ∘ fill u v X) ≠ 0 := by
    rw [map_fill,target,same]
    exact htest
  have h' := Form.independent_nonzero _ hx _ testLabel p h
  rw [map_fill,source] at h'
  exact h'

def ell (x : ℕ → E) := (8*x 11-7*x 10)/24

theorem ell_ne (x : ℕ → E) (hx : AlgebraicIndependent ℚ (x ∘ pos)) :
    ell x ≠ 0 := by
  let p : MvPolynomial (Fin 6) ℚ := 8*MvPolynomial.X 1-7*MvPolynomial.X 0
  intro he
  have hz : MvPolynomial.aeval (x ∘ pos) p=0 := by
    simp only [p,map_sub,map_mul,map_ofNat,MvPolynomial.aeval_X]
    change 8*x 11-7*x 10=0
    exact (div_eq_zero_iff.mp he).resolve_right (by norm_num)
  have hp := algebraicIndependent_iff.mp hx p hz
  have h := congrArg (MvPolynomial.aeval (fun _ : Fin 6 => (1:ℚ))) hp
  norm_num [p] at h

#print axioms label_nonzero
#print axioms ell_ne
end
end MF25.ReflectionSixthPacket.RatJet.Sixth
