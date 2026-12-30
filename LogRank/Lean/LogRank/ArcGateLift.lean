module

public import LogRank.ArcGateBase

/-! The two mixed interactions are permutations of one weighted merge and one identity. -/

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

private theorem permuted_cost {I A C : Type} [Fintype I] [Fintype A] [Fintype C]
    {T : Matrix I A ℝ} {U : Matrix I C ℝ} {c : ℝ} (e : A ≃ C)
    (he : ∀ i a, U i (e a) = T i a) (ht : Cost T c) : Cost U c := by
  intro x
  have hu : U *ᵥ x = T *ᵥ (fun a => x (e a)) := by
    funext i
    change (∑ a, U i a * x a) = _
    rw [← e.sum_comp (fun a => U i a * x a)]
    simp only [he]
    rfl
  rw [hu]
  exact (ht _).trans_eq (congrArg (c * ·) (en_vec_equiv e x))

theorem ident_cost (I : Type) [Fintype I] : Cost (1 : Matrix I I ℝ) 1 := by
  intro x
  rw [one_mulVec,one_mul]

theorem liftL_cost {c : ℝ} (hb : Cost B c) : Cost (liftL B) c := by
  have h := (ident_cost (Key Z d)).kron hb zero_le_one
  rw [one_mul] at h
  refine permuted_cost (prodAssoc _ _ _).symm ?_ h
  rintro ⟨i,j⟩ ⟨a,b,c⟩
  simp [Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,liftL]

theorem liftR_cost {c : ℝ} (hb : Cost B c) : Cost (liftR B) c := by
  have h := (ident_cost (Key Z d)).kron hb zero_le_one
  rw [one_mul] at h
  let e : Key Z d × Duo Z d ≃ Key Z d × Duo Z d :=
    ⟨fun p => (p.2.1,p.1,p.2.2),fun p => (p.2.1,p.1,p.2.2),fun _ => rfl,fun _ => rfl⟩
  refine permuted_cost e ?_ h
  rintro ⟨i,j⟩ ⟨a,b,c⟩
  simp [Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,liftR,e]

theorem liftBoth_cost {c : ℝ} (hb : Cost B c) (hc : 0 ≤ c) :
    Cost (liftBoth B) (c*c) := by
  let e : Duo Z d × Duo Z d ≃ Duo Z d × Duo Z d :=
    ⟨fun p => ((p.1.1,p.2.1),p.1.2,p.2.2),fun p => ((p.1.1,p.2.1),p.1.2,p.2.2),
      fun _ => rfl,fun _ => rfl⟩
  exact permuted_cost e (fun _ _ => rfl) (hb.kron hb hc)

end GateProof

end LogRank.Square.Fast.Arc
