import KSFinalParameters

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


def br (p z : QMat) := p*z - z*p

theorem br_add (a b z : QMat) : br (a+b) z = br a z + br b z := by
  rw [br,br,br,add_mul,mul_add]
  abel

theorem br_scale (a : ℚ) (p z : QMat) : br (a • p) z = a • br p z := by
  rw [br,br,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem br_eq (p z : QMat) : br p z = 0 ↔ p*z=z*p := sub_eq_zero

variable (G : Energy ℚ QMat)

theorem sq_diff (x y : QMat) :
    G.sq (x-y) ≤ 2 * (G.sq x + G.sq y) := by
  have h := G.nonneg (x+y)
  rw [Energy.sq_add] at h
  rw [Energy.sq_sub]
  linarith

theorem sq_plus (x y : QMat) :
    G.sq (x+y) ≤ 2 * (G.sq x + G.sq y) := by
  have h := G.nonneg (x-y)
  rw [Energy.sq_sub] at h
  rw [Energy.sq_add]
  linarith

theorem sq_three (x y z : QMat) :
    G.sq (x+y+z) ≤ 4*(G.sq x+G.sq y+G.sq z) := by
  linarith [sq_plus G (x+y) z,sq_plus G x y,G.nonneg z]

def hasScale (p : QMat) (r : ℚ) : Prop :=
  ∀ z, G.sq (p*z)=r * G.sq z ∧ G.sq (z*p)=r * G.sq z

theorem br_bound (p : QMat) (r a : ℚ) (he : hasScale G p r) (z : QMat) :
    G.sq (br (a • p) z) ≤ 4 * (a^2*r) * G.sq z := by
  rw [br_scale,Energy.sq_smul,br]
  have h := sq_diff G (p*z) (z*p)
  rw [(he z).1,(he z).2] at h
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

theorem br_small (p q r : QMat) (b e : ℚ) (hp : hasScale G p d)
    (hq : hasScale G q 1) (hr : hasScale G r 1) (z : QMat) :
    G.sq (br ((2*b*e) • p + (3*b*e) • q + (6*b*e) • r) z)
      ≤ 16 * (4*d+45)*(b*e)^2 * G.sq z := by
  rw [br_add,br_add]
  have h := sq_three G (br ((2*b*e) • p) z) (br ((3*b*e) • q) z) (br ((6*b*e) • r) z)
  linarith [br_bound G p d (2*b*e) hp z,br_bound G q 1 (3*b*e) hq z,
    br_bound G r 1 (6*b*e) hr z]

/-- A dominant rational component in a commuting perturbation can be
    recovered from the whole commutant without diagonalization. -/
theorem dominant (P S z : QMat) (a : ℚ) (hp : P*P= -1) (hg : hasScale G P 1)
    (hs : P*S=S*P)
    (hsmall : ∀ w, w≠0 → G.sq (br S w) < 4*a^2 * G.sq w)
    (hz : (a • P+S)*z=z*(a • P+S)) : P*z=z*P := by
  let W := a • P + S
  let y := br P z
  have hc : W*P=P*W := by
    unfold W
    rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hs]
  have hy : W*y=y*W := by
    change W*z=z*W at hz
    unfold y br
    rw [mul_sub,sub_mul,← mul_assoc,hc,mul_assoc,hz,← mul_assoc W z,hz,
        mul_assoc z W,hc,mul_assoc,mul_assoc]
  have ha : y*P= -(P*y) := by
    unfold y br
    rw [sub_mul,mul_sub,mul_assoc P z, mul_assoc z P,← mul_assoc P P,hp,mul_neg,
        mul_one,neg_mul,one_mul,neg_sub]
  have hbr : br S y = (-2*a) • (P*y) := by
    have h := (br_eq _ _).mpr hy
    unfold W at h
    rw [br_add,br_scale,show br P y=P*y-y*P from rfl,ha,sub_neg_eq_add,← two_smul ℚ,smul_smul] at h
    rw [neg_mul,mul_comm,neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  apply (br_eq P z).mp
  change y = 0
  by_contra hne
  have h := hsmall y hne
  rw [hbr,Energy.sq_smul,(hg y).1] at h
  linarith

end Quartic
end
end KSFinal
