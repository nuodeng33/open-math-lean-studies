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
end MF25.FixedFlagNorm
