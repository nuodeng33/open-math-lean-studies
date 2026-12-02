import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Monic

/-! Ordered extraction of the two finite root groups over test rings,
including rings with nilpotents. -/
namespace MF25.FixedFlagNorm
open Polynomial

theorem fixed_root_groups {S : Type*} [CommRing S] {d p D P H : S[X]}
    (hd : d.Monic) (hp : p.Monic) (h₁ : IsCoprime d P)
    (h₂ : IsCoprime p D) (hm : D*P = d*p*H) :
    ∃! q : S[X] × S[X], D=d*q.1 ∧ P=p*q.2 ∧ q.1*q.2=H := by
  obtain ⟨a,b,ha⟩ := h₁
  obtain ⟨c,e,hc⟩ := h₂
  let A := a*D+b*p*H
  let B := c*P+e*d*H
  have hD : D=d*A := by
    dsimp [A]
    linear_combination -D*ha+b*hm
  have hP : P=p*B := by
    dsimp [B]
    linear_combination -P*hc+e*hm
  have hAB : A*B=H := by
    apply (hd.mul hp).isRegular.left
    change (d*p)*(A*B)=(d*p)*H
    calc (d*p)*(A*B)=(d*A)*(p*B) := by ring
         _ = _ := by rw [← hD, ← hP, hm]
  refine ⟨(A,B), ⟨hD,hP,hAB⟩, ?_⟩
  intro y hy
  apply Prod.ext
  · exact hd.isRegular.left (hy.1.symm.trans hD)
  · exact hp.isRegular.left (hy.2.1.symm.trans hP)

#print axioms fixed_root_groups

/-- The 28- and 23-slot cut leaves a single column above the generic lower
product space. These are its two next coefficients and its fifth offset. -/
theorem upper_product_head {S : Type*} [CommRing S] (A B k l χ : S) :
    let d := A+k
    let e := B+l
    let u := χ+A*l+B*k
    let p := A+2*d
    let q := B+2*e
    let r := χ+2*u+2*A*e+2*B*d+2*d*e
    let y := 2*χ+u+2*A*e+2*B*d+2*A*B
    2*(2*A+d)=p+3*A ∧ 2*(2*B+e)=q+3*B ∧ 2*y=2*r+9*A*B-p*q := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> ring

theorem strong_A_angle {S : Type*} [Field S] [CharZero S] (d m : S)
    (h28 : d+m=1/4) (h26 : -m/2+d/2+d=0) : d=1/16 ∧ m=3/16 := by
  constructor
  · linear_combination (1/4:S)*h28+(1/2:S)*h26
  · linear_combination (3/4:S)*h28-(1/2:S)*h26

#print axioms upper_product_head
#print axioms strong_A_angle
end MF25.FixedFlagNorm
