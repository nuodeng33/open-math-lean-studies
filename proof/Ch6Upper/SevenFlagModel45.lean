module
public import MatrixCertificates.MultiplicationThirty
import all MatrixCertificates.MultiplicationThirtyRel
public import MatrixCertificates.Degree30Membership
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
namespace MF25.SevenFlag
open MultiplicationBudget.Degree30

/-- The original forty-five-coordinate map of SEVEN-FLAG Eq. (2), in
literal ascending untruncated coefficient arrays. No extra free parameter. -/
def flagLin {A : Type*} [Add A] [Mul A] : List A → List (List A) → List A
  | a::as, p::ps => padd (pscale a p) (flagLin as ps)
  | _, _ => []

def flagQ {A : Type*} [Zero A] [One A] (w : Fin 45 → A) : List A := [0,0,0,w 0,1]
def flagR {A : Type*} [Zero A] [One A] [Add A] (w : Fin 45 → A) : List A :=
  [0,0,0,w 3,0,w 2,w 1,w 0+w 0,1]

def flag44Parts {A : Type*} [Zero A] [One A] [Add A] [Mul A] [Neg A]
    (w : Fin 45 → A) : List A × List A :=
  let X : List A := [0,1]
  let X2 : List A := [0,0,1]
  let Q := flagQ w
  let R := flagR w
  let T := [X,X2,Q,R]
  let H := pmul (padd R (flagLin [w 4,w 5,w 6] [X,X2,Q]))
    (padd Q (flagLin [w 7,w 8] [X,X2]))
  let B1 := pmul (padd H (flagLin [w 9,w 10,w 11,w 12] T))
    (padd H (flagLin [w 13,w 14,w 15,w 16] T))
  let B2 := pmul (padd H (flagLin [w 17,w 18,w 19,w 20] T))
    (padd H (flagLin [w 21,w 22,w 23,w 24] T))
  let D := padd B2 (pscale (-1) B1)
  let W := [[1],X,X2,Q,R,H]
  let F := padd (padd B1 (pscale (w 25) D)) (flagLin [w 27,w 28,w 29,w 30,w 31,w 32] W)
  let G := padd D (flagLin [w 33,w 34,w 35,w 36,w 37,w 38] W)
  let Y := padd (pscale (w 26) (pmul F G)) (flagLin [w 39,w 40,w 41,w 42,w 43,w 44] W)
  (Y,D)

def flag44Values {A : Type*} [Zero A] [One A] [Add A] [Mul A] [Neg A]
    (w : Fin 45 → A) (i : Fin 45) : A := (flag44Parts w).1[i.val]?.getD 0

def flag44Lambda {A : Type*} [Zero A] [One A] [Add A] [Mul A] [Neg A]
    (w : Fin 45 → A) : A := (flag44Parts w).2[20]?.getD 0

section Relation
variable {A B : Type*} [Zero A] [One A] [Add A] [Mul A] [Neg A]
  [Zero B] [One B] [Add B] [Mul B] [Neg B]
variable (P : A → B → Prop)
variable (hz : P 0 0) (ho : P 1 1) (hn : P (-1) (-1))
variable (ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d))
variable (hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d))

include ha hm in
omit [Zero A] [Zero B] [One A] [One B] [Neg A] [Neg B] in
private theorem flagLin_rel {w : List A} {p : List (List A)}
    {v : List B} {q : List (List B)}
    (hw : List.Forall₂ P w v) (hp : List.Forall₂ (List.Forall₂ P) p q) :
    List.Forall₂ P (flagLin w p) (flagLin v q) := by
  induction hw generalizing p q with
  | nil => exact .nil
  | cons hw htail ih =>
    cases hp with
    | nil => exact .nil
    | cons hp hrest => exact padd_rel P ha (pscale_rel P hm hw hp) (ih hrest)

attribute [local irreducible] padd pmul pscale flagLin
set_option maxHeartbeats 600000 in
include hz ho hn ha hm in
theorem flag44Parts_rel (w : Fin 45 → A) (v : Fin 45 → B) (h : ∀ i, P (w i) (v i)) :
    List.Forall₂ P (flag44Parts w).1 (flag44Parts v).1 ∧
      List.Forall₂ P (flag44Parts w).2 (flag44Parts v).2 := by
  have h0 : List.Forall₂ P ([1] : List A) ([1] : List B) := .cons ho .nil
  have h1 : List.Forall₂ P ([0,1] : List A) ([0,1] : List B) := .cons hz h0
  have h2 : List.Forall₂ P ([0,0,1] : List A) ([0,0,1] : List B) := .cons hz h1
  have hQ : List.Forall₂ P (flagQ w) (flagQ v) := .cons hz (.cons hz (.cons hz (.cons (h 0) h0)))
  have hR : List.Forall₂ P (flagR w) (flagR v) := .cons hz (.cons hz (.cons hz
    (.cons (h 3) (.cons hz (.cons (h 2) (.cons (h 1) (.cons (ha (h 0) (h 0)) h0)))))))
  have hT := List.Forall₂.cons h1 (.cons h2 (.cons hQ (.cons hR .nil)))
  have hT3 := List.Forall₂.cons h1 (.cons h2 (.cons hQ .nil))
  have hT2 := List.Forall₂.cons h1 (.cons h2 .nil)
  have hU := flagLin_rel P ha hm (.cons (h 4) (.cons (h 5) (.cons (h 6) .nil))) hT3
  have hV := flagLin_rel P ha hm (.cons (h 7) (.cons (h 8) .nil)) hT2
  have hH := pmul_rel P hz ha hm (padd_rel P ha hR hU) (padd_rel P ha hQ hV)
  have hU1 := flagLin_rel P ha hm (.cons (h 9) (.cons (h 10) (.cons (h 11) (.cons (h 12) .nil)))) hT
  have hV1 := flagLin_rel P ha hm (.cons (h 13) (.cons (h 14) (.cons (h 15) (.cons (h 16) .nil)))) hT
  have hU2 := flagLin_rel P ha hm (.cons (h 17) (.cons (h 18) (.cons (h 19) (.cons (h 20) .nil)))) hT
  have hV2 := flagLin_rel P ha hm (.cons (h 21) (.cons (h 22) (.cons (h 23) (.cons (h 24) .nil)))) hT
  have hB1 := pmul_rel P hz ha hm (padd_rel P ha hH hU1) (padd_rel P ha hH hV1)
  have hB2 := pmul_rel P hz ha hm (padd_rel P ha hH hU2) (padd_rel P ha hH hV2)
  have hD := padd_rel P ha hB2 (pscale_rel P hm hn hB1)
  have hW := List.Forall₂.cons h0 (.cons h1 (.cons h2 (.cons hQ (.cons hR (.cons hH .nil)))))
  have hGl := flagLin_rel P ha hm (.cons (h 27) (.cons (h 28) (.cons (h 29) (.cons (h 30) (.cons (h 31) (.cons (h 32) .nil)))))) hW
  have hJl := flagLin_rel P ha hm (.cons (h 33) (.cons (h 34) (.cons (h 35) (.cons (h 36) (.cons (h 37) (.cons (h 38) .nil)))))) hW
  have hLl := flagLin_rel P ha hm (.cons (h 39) (.cons (h 40) (.cons (h 41) (.cons (h 42) (.cons (h 43) (.cons (h 44) .nil)))))) hW
  have hF := padd_rel P ha (padd_rel P ha hB1 (pscale_rel P hm (h 25) hD)) hGl
  have hG := padd_rel P ha hD hJl
  have hY := padd_rel P ha (pscale_rel P hm (h 26) (pmul_rel P hz ha hm hF hG)) hLl
  unfold flag44Parts
  dsimp only
  exact ⟨hY,hD⟩

include hz ho hn ha hm in
theorem flag44Values_rel (w : Fin 45 → A) (v : Fin 45 → B) (h : ∀ i, P (w i) (v i))
    (i : Fin 45) : P (flag44Values w i) (flag44Values v i) :=
  getD_rel P hz (flag44Parts_rel P hz ho hn ha hm w v h).1 i.val

include hz ho hn ha hm in
theorem flag44Lambda_rel (w : Fin 45 → A) (v : Fin 45 → B) (h : ∀ i, P (w i) (v i)) :
    P (flag44Lambda w) (flag44Lambda v) :=
  getD_rel P hz (flag44Parts_rel P hz ho hn ha hm w v h).2 20
end Relation

#print axioms flag44Parts_rel
#print axioms flag44Values_rel
#print axioms flag44Lambda_rel
end MF25.SevenFlag
