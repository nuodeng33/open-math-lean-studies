module

public import LogRank.ArcGateStack

/-! A stack intertwines maps between arbitrary finite input alphabets. -/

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

variable {I K A : Type} {n : ℕ}

def tensorMap (M : Matrix K A ℝ) (n : ℕ) : Matrix (Tape K n) (Tape A n) ℝ :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

theorem tensor_cons (M : Matrix K A ℝ) (i : K) (j : A) (x : Tape K n) (y : Tape A n) :
    tensorMap M (n+1) (Match.cons i x) (Match.cons j y) =
      M i j * tensorMap M n x y := by
  simp only [tensorMap,of_apply,Fin.prod_univ_succ,Match.cons_zero,Match.cons_succ]

variable [Fintype A]

theorem tensor_apply (M : Matrix K A ℝ) (x : Tape A (n+1) → ℝ)
    (i : K) (y : Tape K n) :
    (tensorMap M (n+1) *ᵥ x) (Match.cons i y) =
      ∑ j, M i j * (tensorMap M n *ᵥ fun z => x (Match.cons j z)) y := by
  simp only [mulVec,dotProduct]
  rw [Match.sum_cons]
  simp only [tensor_cons,mul_assoc,mul_sum]

variable [Fintype K]

omit [Fintype A] in
theorem wideStack_comp (T : Matrix I (K × K) ℝ) (M : Matrix K A ℝ) (n : ℕ) :
    wideStack T n * kronecker (tensorMap M n) (tensorMap M n) =
      wideStack (T * kronecker M M) n := by
  induction n with
  | zero =>
    ext x y
    rw [wideStack,wideStack,Matrix.mul_apply,Fintype.sum_unique]
    simp [tensorMap]
  | succ n ih =>
    ext x y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot I n).surjective x
    obtain ⟨⟨⟨a,b⟩,u,v⟩,rfl⟩ := (packS A n n).surjective y
    change _ = wideStack _ _ (Match.cons i x) (Match.cons a u,Match.cons b v)
    rw [wideStack_cons,← ih,Matrix.mul_apply,← (packS K n n).sum_comp,
      Fintype.sum_prod_type,Matrix.mul_apply,Matrix.mul_apply,sum_mul_sum]
    refine sum_congr rfl fun ⟨j,k⟩ _ => sum_congr rfl fun ⟨w,z⟩ _ => ?_
    change wideStack T _ (Match.cons i x) (Match.cons j w,Match.cons k z) *
      (tensorMap M _ (Match.cons j w) (Match.cons a u) *
       tensorMap M _ (Match.cons k z) (Match.cons b v)) =
      T i (j,k) * (M j a * M k b) *
        (wideStack T _ x (w,z) * (tensorMap M _ w u * tensorMap M _ z v))
    rw [wideStack_cons,tensor_cons,tensor_cons]
    ring

theorem wideStack_pair (T : Matrix I (K × K) ℝ) (M : Matrix K A ℝ)
    (x : Tape A n → ℂ) :
    applyC (wideStack T n) (ct (applyC (tensorMap M n) x) (applyC (tensorMap M n) x)) =
      applyC (wideStack (T * kronecker M M) n) (ct x x) := by
  rw [← applyC_kron,← applyC_comp,wideStack_comp]

end GateProof

end LogRank.Square.Fast.Arc
