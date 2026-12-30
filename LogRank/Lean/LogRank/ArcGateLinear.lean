module

public import LogRank.ArcGateRestrict

/-! Separate the first-order cancellation from the three mixed interactions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

def tuned (B : Bi Z d) (G J : Op Z d) (t : ℝ) :=
  gate B G * kronecker (dial G J t) (dial G J t)

namespace GateProof

def core (G J : Op Z d) (t : ℝ) : Bi Z d :=
  G * Arc.link Z d * kronecker (patch G J t) (patch G J t)

theorem kron_comp {I A C X Y U : Type} [Fintype A] [Fintype Y]
    (R : Matrix I A ℝ) (S : Matrix X Y ℝ) (P : Matrix A C ℝ) (Q : Matrix Y U ℝ) :
    kronecker R S * kronecker P Q = kronecker (R*P) (S*Q) := by
  simp only [Matrix.kronecker,Matrix.mul_kronecker_mul]

omit [Fintype Z] in
theorem patch_self (G : Op Z d) (t : ℝ) : patch G G t = G := by
  rw [patch,sub_self,smul_zero,add_zero]

theorem patch_keep (hgg : G*G=G) (hgj : G*J=G) (t : ℝ) :
    G * patch G J t = G := by
  rw [patch,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,hgg,hgj,
    sub_self,smul_zero,add_zero]

theorem lower_identity (hgg : G*G = G) (hgj : G*J = G)
    (he : B = G*Arc.link Z d*kronecker G G) (t : ℝ) :
    G * (Arc.link Z d - B) * kronecker (patch G J t) (patch G J t) =
    core G J t - core G G t := by
  rw [Matrix.mul_sub,Matrix.sub_mul,he,← Matrix.mul_assoc G (G*Arc.link Z d),
    ← Matrix.mul_assoc G G,hgg,Matrix.mul_assoc _ (kronecker G G),kron_comp,
    patch_keep hgg hgj,core,core,patch_self]

theorem tuned_eq (hgg : G*G=G) (hgj : G*J=G)
    (he : B=G*Arc.link Z d*kronecker G G) (t : ℝ) :
    tuned B G J t =
      (core G J t - core G G t) * kronecker (firstArm Z d) (firstArm Z d) -
      G*Arc.link Z d * mixedGate G J t := by
  rw [tuned,gate,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc G (Arc.link Z d - B),
    Matrix.mul_assoc (G * (Arc.link Z d - B)),kron_comp,first_dial,← kron_comp,
    ← Matrix.mul_assoc _ (kronecker (patch G J t) _),lower_identity hgg hgj he]
  rw [mixedGate,he,← Matrix.mul_assoc G (G*Arc.link Z d*kronecker G G),
    ← Matrix.mul_assoc G (G*Arc.link Z d),← Matrix.mul_assoc G G,hgg]
  simp only [Matrix.mul_assoc]

end GateProof

end LogRank.Square.Fast.Arc
