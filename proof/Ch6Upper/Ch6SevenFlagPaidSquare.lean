module
public import Ch6Upper.Ch6SevenFlagProjectivePayment

@[expose] public section

/-! Exact original exceptional 8×8 paid cancellation algebra:
Q = X⁴+tX³; A is the old degree-eight monic product representative.
This module establishes the explicit six known directions modulo the
old space. Recovering these hypotheses from the actual first four
gates is a separate history lemma. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds

noncomputable section
variable {K : Type} [Field K]

def fourLow (Q : K[X]) (u : Fin 4→K) : K[X] :=
  C (u 0) + C (u 1)*X + C (u 2)*X^2 + C (u 3)*Q

def oldPart (Q : K[X]) (u v : Fin 4→K) : K[X] :=
  C (u 0*v 0) + C (u 0*v 1+u 1*v 0)*X +
  C (u 0*v 2+u 1*v 1+u 2*v 0)*X^2 +
  C (u 2*v 2+u 0*v 3+u 3*v 0)*Q

def newPart (Q : K[X]) (t : K) (u v : Fin 4→K) : K[X] :=
  C (u 1*v 2+u 2*v 1-t*u 2*v 2)*X^3 +
  C (u 1*v 3+u 3*v 1)*X*Q +
  C (u 2*v 3+u 3*v 2)*X^2*Q

theorem low_product (Q : K[X]) (t : K)
    (hQ : Q=X^4+C t*X^3) (u v : Fin 4→K) :
    fourLow Q u*fourLow Q v = oldPart Q u v + newPart Q t u v + C (u 3*v 3)*Q^2 := by
  simp only [fourLow,oldPart,newPart,hQ,map_add,map_mul,map_sub]
  ring

variable {V : Space K} {Q A : K[X]} {t : K}

theorem oldPart_mem (h1 : (1:K[X])∈V) (hX : (X:K[X])∈V)
    (h2 : (X^2:K[X])∈V) (hQ : Q∈V) (u v : Fin 4→K) : oldPart Q u v∈V := by
  have cm (a : K) (p : K[X]) (hp : p∈V) : C a*p∈V := by
    simpa only [smul_eq_C_mul] using V.smul_mem a hp
  unfold oldPart
  exact V.add_mem (V.add_mem (V.add_mem (scalar_mem h1 _) (cm _ _ hX))
    (cm _ _ h2)) (cm _ _ hQ)

/-- All low products can be reduced using the actual paid monic
degree-eight product with both quartic coordinates one. -/
theorem low_square_mod (h1 : (1:K[X])∈V) (hX : (X:K[X])∈V)
    (h2 : (X^2:K[X])∈V) (hQ : Q∈V) (hA : A∈V)
    (hq : Q=X^4+C t*X^3)
    (U W : Fin 4→K) (hU : U 3=1) (hW : W 3=1)
    (v : K[X]) (hv : v∈V) (hpaid : fourLow Q U*fourLow Q W=A+v)
    (u w : Fin 4→K) :
    ∃ b∈V, ∃ a c d : K,
      fourLow Q u*fourLow Q w = b+C a*X^3+C c*X*Q+C d*X^2*Q := by
  have hfix := low_product Q t hq U W
  rw [hpaid,hU,hW,mul_one,C_1,one_mul] at hfix
  let Z := A+v-oldPart Q U W
  have hZ : Z∈V := V.sub_mem (V.add_mem hA hv) (oldPart_mem h1 hX h2 hQ U W)
  have hsq : Q^2=Z-newPart Q t U W := by
    dsimp [Z]
    linear_combination -hfix
  let c0 := u 3*w 3
  refine ⟨oldPart Q u w+c0 • Z,
    V.add_mem (oldPart_mem h1 hX h2 hQ u w) (V.smul_mem _ hZ),
    u 1*w 2+u 2*w 1-t*u 2*w 2-c0*(U 1*W 2+U 2*W 1-t*U 2*W 2),
    u 1*w 3+u 3*w 1-c0*(U 1*W 3+U 3*W 1),
    u 2*w 3+u 3*w 2-c0*(U 2*W 3+U 3*W 2),?_⟩
  rw [low_product Q t hq u w,hsq]
  simp only [newPart,smul_eq_C_mul,map_add,map_mul,map_sub]
  unfold c0
  simp only [map_mul]
  ring

def paidSix (Q A : K[X]) : Fin 6→K[X] :=
  ![A*X,A*X^2,A*Q,X^3,X*Q,X^2*Q]

/-- Two actually paid monic degree-sixteen products of degree-eight
factors can differ modulo V only by these six known directions. -/
theorem paid_square_six (h1 : (1:K[X])∈V) (hX : (X:K[X])∈V)
    (h2 : (X^2:K[X])∈V) (hQ : Q∈V) (hA : A∈V)
    (hq : Q=X^4+C t*X^3)
    (U W : Fin 4→K) (hU : U 3=1) (hW : W 3=1)
    (v : K[X]) (hv : v∈V) (hpaid : fourLow Q U*fourLow Q W=A+v)
    (w : K[X]) (hw : w∈V) (u v' u' w' : Fin 4→K)
    (hold : (A+fourLow Q u')*(A+fourLow Q w')=w) :
    ∃ b∈V, ∃ c : Fin 6→K,
      (A+fourLow Q u)*(A+fourLow Q v')-b = ∑ i,c i • paidSix Q A i := by
  obtain ⟨b,hb,l,m,n,he⟩ :=
    low_square_mod h1 hX h2 hQ hA hq U W hU hW v hv hpaid u v'
  obtain ⟨b',hb',l',m',n',he'⟩ :=
    low_square_mod h1 hX h2 hQ hA hq U W hU hW v hv hpaid u' w'
  let d : Fin 4→K := fun i=>u i+v' i-u' i-w' i
  refine ⟨w+b-b'+d 0 • A,V.add_mem (V.sub_mem (V.add_mem hw hb) hb')
    (V.smul_mem _ hA), ![d 1,d 2,d 3,l-l',m-m',n-n'],?_⟩
  simp only [paidSix,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero,smul_eq_C_mul,map_sub]
  dsimp [d]
  simp only [map_add,map_sub]
  calc
    _ = A*(fourLow Q u+fourLow Q v'-fourLow Q u'-fourLow Q w')+
        fourLow Q u*fourLow Q v'-fourLow Q u'*fourLow Q w'-(b-b')-C (d 0)*A := by
          rw [←hold]
          simp only [d,map_add,map_sub]
          ring
    _ = _ := by
      rw [he,he']
      simp only [fourLow,d,map_add,map_sub]
      ring

#print axioms low_product
#print axioms low_square_mod
#print axioms paid_square_six
end
end MF25.SevenFlag
