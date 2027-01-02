module

public import LogRank.AmberBase
public import LogRank.SkylarkEmbed

/-! The one-letter suffixes form an orthonormal copy disjoint from the original alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Amber (old tag)

def signs (Z I : Type) (hd : 1 ≤ d) : Matrix (Key (Z ⊕ I) d) I ℝ :=
  Matrix.of fun w i => if w = tag Z hd i then 1 else 0

theorem signs_basis (hd : 1 ≤ d) :
    (signs Z I hd)ᵀ * signs Z I hd = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply,signs,of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    ite_true,Function.Embedding.apply_eq_iff_eq,Matrix.one_apply]

theorem signs_short (hd : 1 ≤ d) :
    Contractive (signs Z I hd) := columns_shorten _ (signs_basis hd)

theorem separate (hd : 1 ≤ d) :
    (inject d (old Z I))ᵀ * signs Z I hd = 0 := by
  ext i j
  have h : along d (old Z I) i ≠ tag Z hd j := by
    intro he
    have ht : i.val.map (old Z I) = [Sum.inr j] := congrArg Subtype.val he
    have hl : Sum.inr j ∈ i.val.map (old Z I) := by rw [ht]; simp
    obtain ⟨q,_,hq⟩ := List.mem_map.mp hl
    cases hq
  rw [Matrix.mul_apply]
  simp only [transpose_apply,inject,signs,of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true,ite_eq_right h,Matrix.zero_apply]

theorem multiply_signs (hd : 1 ≤ d) (U : Op (Z ⊕ I) d) (i : I) :
    (U * signs Z I hd).col i = U.col (tag Z hd i) := by
  funext w
  simp [Matrix.mul_apply,signs,mul_ite]

end LogRank.Skylark
