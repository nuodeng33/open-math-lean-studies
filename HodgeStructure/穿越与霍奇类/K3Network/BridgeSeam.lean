import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace KSBridge

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

structure Seam (e h : K) (a b : R) : Prop where
  cover : e+h=1
  ab : a*b=(e*h) • (1:R)
  ba : b*a=(e*h) • (1:R)

variable {e h : K} {a b : R}

theorem blocks (t : Seam e h a b) :
    (e • (1:R))*(e • (1:R)) + a*b = e • (1:R) ∧
    (e • (1:R))*a + a*(h • (1:R)) = a ∧
    b*(e • (1:R)) + (h • (1:R))*b = b ∧
    b*a + (h • (1:R))*(h • (1:R)) = h • (1:R) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [smul_mul_assoc,one_mul,smul_smul,t.ab,←add_smul,←mul_add,t.cover,mul_one]
  · rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,←add_smul,t.cover,one_smul]
  · rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul,←add_smul,t.cover,one_smul]
  · rw [t.ba,smul_mul_assoc,one_mul,smul_smul,←add_smul,←add_mul,t.cover,one_mul]

theorem pos_frame (t : Seam e h a b) (p : K) (hp : p*e=1) :
    (e • (1:R)) + a*(p • b) = 1 ∧
      b + h • (p • b) = p • b ∧
      (p • b)*(e • (1:R)) = b ∧
      (p • b)*a = h • (1:R) := by
  have he : p*(e*h)=h := by rw [←mul_assoc,hp,one_mul]
  have hs : 1+h*p=p := by
    rw [←hp,mul_comm p e,←add_mul,t.cover,one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_smul_comm,t.ab,smul_smul,he,←add_smul,t.cover,one_smul]
  · rw [smul_smul]
    have h₁ := congrArg (fun x : K => x • b) hs
    rw [add_smul, one_smul] at h₁
    exact h₁
  · rw [smul_mul_assoc,mul_smul_comm,mul_one,smul_smul,hp,one_smul]
  · rw [smul_mul_assoc,t.ba,smul_smul,he]

theorem neg_frame (t : Seam e h a b) (q : K) (hq : q*h=1) :
    (h • (1:R)) + b*(q • a) = 1 ∧
      a + e • (q • a) = q • a ∧
      (q • a)*(h • (1:R)) = a ∧
      (q • a)*b = e • (1:R) :=
  pos_frame (show Seam h e b a from
    ⟨(add_comm _ _).trans t.cover,t.ba.trans (by rw [mul_comm e h]),
      t.ab.trans (by rw [mul_comm e h])⟩) _ hq

end KSBridge
