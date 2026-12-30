module

public import LogRank.ArcGateLift

/-! Moving coefficient maps through a fixed permutation of tensor positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

section
variable {A C U : Type} [Fintype A] [Fintype C] [Fintype U]
  (e : A × C ≃ U) (R : Matrix (Key Z d) A ℝ) (S : Matrix (Key Z d) C ℝ)

def twist : Matrix (Duo Z d) U ℝ :=
  (kronecker R S).submatrix id e.symm

omit [Fintype Z] [Fintype A] [Fintype C] [Fintype U] in
theorem twist_at (i : Duo Z d) (a : A) (c : C) :
    twist e R S i (e (a,c)) = R i.1 a * S i.2 c := by
  rw [twist,submatrix_apply,e.symm_apply_apply]
  rfl

omit [Fintype Z] in
theorem twist_vec (x : U → ℝ) :
    twist e R S *ᵥ x = kronecker R S *ᵥ (fun p => x (e p)) := by
  funext i
  change (∑ p, twist e R S i p * x p) = _
  rw [← e.sum_comp (fun p => twist e R S i p * x p)]
  exact sum_congr rfl fun ⟨a,c⟩ _ => congrArg (· * _) (twist_at e R S i a c)

omit [Fintype A] [Fintype C] [Fintype U] in
theorem twist_out (G : Op Z d) :
    kronecker G G * twist e R S = twist e (G*R) (G*S) := by
  ext i p
  change _ = (kronecker (G*R) (G*S)) i (e.symm p)
  conv_rhs => rw [Matrix.kronecker,Matrix.mul_kronecker_mul]
  rfl

omit [Fintype Z] in
theorem twist_in (V : Matrix U U ℝ) (X : Matrix A A ℝ) (Y : Matrix C C ℝ)
    (he : ∀ p q : A × C, V (e p) (e q) = X p.1 q.1 * Y p.2 q.2) :
    twist e R S * V = twist e (R*X) (S*Y) := by
  ext i p
  obtain ⟨⟨a,c⟩,rfl⟩ := e.surjective p
  rw [twist_at,Matrix.mul_apply,← e.sum_comp (fun q => twist e R S i q * V q (e (a,c))),
    Fintype.sum_prod_type,Matrix.mul_apply,Matrix.mul_apply,sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [twist_at,he]
  dsimp only
  ring

omit [Fintype Z] [Fintype A] [Fintype C] [Fintype U] in
theorem twist_subL (R' : Matrix (Key Z d) A ℝ) :
    twist e R S - twist e R' S = twist e (R-R') S := by
  ext i p
  obtain ⟨⟨a,c⟩,rfl⟩ := e.surjective p
  rw [Matrix.sub_apply,twist_at,twist_at,twist_at,Matrix.sub_apply,sub_mul]

omit [Fintype Z] [Fintype A] [Fintype C] [Fintype U] in
theorem twist_subR (S' : Matrix (Key Z d) C ℝ) :
    twist e R S - twist e R S' = twist e R (S-S') := by
  ext i p
  obtain ⟨⟨a,c⟩,rfl⟩ := e.surjective p
  rw [Matrix.sub_apply,twist_at,twist_at,twist_at,Matrix.sub_apply,mul_sub]

end

end GateProof

end LogRank.Square.Fast.Arc
