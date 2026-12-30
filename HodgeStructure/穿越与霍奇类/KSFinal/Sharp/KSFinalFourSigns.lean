import KSFinalSupply

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

namespace Frame
variable (B : Frame Q n)

open Forms
variable (v : Module.Basis J K (even Q)) [Invertible (2:K)]

/-- Four choices of a right bivector give every combination of the
    commutation sign and the adjoint sign. -/
theorem four_signs (p q r : Fin (n+1)) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (C : (Square K J)ˣ) (hc : C.val.transpose = -C.val)
    (he : C.val = LinearMap.BilinForm.toMatrix v (pairing (B.biv p q))) :
    ∀ flip neg : Bool, Nonempty (Family.Companion (B.matrices v (B.b 0) (B.norm 0))
      (adjoint C hc) flip neg) := by
  intro f m
  cases f <;> cases m
  · apply B.right_companion v C hc _ he false false (B.biv p r) (B.biv p q)
      (B.biv_unit _ _) (B.biv_unit _ _) (B.biv_commute hp hr) (B.biv_commute hp hq) _
      (B.share_first hpr hpq hqr.symm)
    rw [B.biv_reverse hpr,mul_neg,B.share_first hpq hpr hqr,neg_neg]
    rfl
  · apply B.right_companion v C hc _ he false true (B.biv p q) (B.biv p r)
      (B.biv_unit _ _) (B.biv_unit _ _) (B.biv_commute hp hq) (B.biv_commute hp hr) _
      (B.share_first hpq hpr hqr)
    rw [B.biv_reverse hpq,mul_neg]
    rfl
  · apply B.right_companion v C hc _ he true false (B.biv 0 p) (B.biv p q)
      (B.biv_unit _ _) (B.biv_unit _ _) (B.biv_anti_left hp.symm) (B.biv_commute hp hq) _
      (B.share_middle hp.symm hq.symm hpq)
    rw [B.biv_reverse hp.symm,mul_neg]
    exact (B.share_middle hp.symm hq.symm hpq).symm
  · apply B.right_companion v C hc _ he true true (B.biv 0 r) (B.biv p r)
      (B.biv_unit _ _) (B.biv_unit _ _) (B.biv_anti_left hr.symm) (B.biv_commute hp hr) _
      (B.share_last hr.symm hp.symm hpr.symm)
    rw [B.biv_reverse hr.symm,mul_neg,B.two_commute hp hpr hq hqr]
    rfl

end Frame
end
end KSFinal
