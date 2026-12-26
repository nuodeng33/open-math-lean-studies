module

public import AffineB.Coords

/-! Universal polynomials in the four character blocks. The seventh coefficient of the twelfth-degree factor is forced over any commutative ring. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {R S : Type} [CommRing R] [CommRing S]

def octic (x : Labels R) : R[X] :=
  X^8 + C (x 21)*X^6 + C (x 13)*X^5 + C (x 29)*X^3 +
  lin4 (x 14) (x 22) (x 1) + C (x 0)

def seventh (x : Labels R) :=
  x 29 + x 21*x 15 + x 13*x 23 - 2*x 21*x 13

def twelfth (x : Labels R) : R[X] :=
  X^12 + C (x 23)*X^10 + C (x 15)*X^9 + C (x 4)*X^8 +
  C (seventh x)*X^7 + C (x 24)*X^6 + C (x 16)*X^5 + C (x 30)*X^3 +
  lin4 (x 17) (x 25) (x 3) + C (x 2)

def adj (x : Labels R) := lin4 (x 18) (x 26) (x 7) + C (x 6)
def term (x : Labels R) := lin4 (x 19) (x 27) (x 9) + C (x 8)
def residual (x : Labels R) := lin4 (x 20) (x 28) (x 12) + C (x 11)

def F (x : Labels R) : R[X] :=
  twelfth x * (octic x * (twelfth x + C (x 5) * octic x + adj x) + term x) +
    C (x 10) * octic x + residual x

def h (x : Labels R) :=
  x 29 - x 21*(x 15-x 13) - x 13*(x 23-x 21) + 2*(x 23-x 21)*(x 15-x 13)

lemma map_F (f : R →+* S) (x : Labels R) : (F x).map f = F (f ∘ x) := by
  simp only [F,twelfth,octic,adj,term,residual,lin4,lin2,Function.comp_apply,
    Polynomial.map_pow,map_X,Polynomial.map_mul,Polynomial.map_add,map_C]
  simp only [seventh,map_add,map_ofNat,map_sub,map_mul,Function.comp_apply]

lemma map_h (f : R →+* S) (x : Labels R) : f (h x) = h (f ∘ x) := by
  simp only [h,Function.comp_apply,map_add,map_ofNat,map_sub,map_mul]

variable {K : Type} [Field K]

lemma F_eq (x : Labels K) : F x = output (decode x).1 (decode x).2 := by
  have he : x 29 + x 21 * (x 15 - x 13) + x 13 * (x 23 - x 21) = seventh x := by
    unfold seventh
    ring
  simp only [output,Prefix.last,Prefix.octic,pref,crown,decode,low_eval,smul_eq_C_mul,
    he,add_sub_cancel,F,twelfth,octic,adj,term,residual,add_assoc]

lemma h_eq (x : Labels K) : h x = (decode x).1.h := rfl

end
end MultiplicationBudget.AffineB
