module

public import LogRank.FastInvFactor
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.CardEmbedding

/-! In each of the two halves, move an ordered list of distinct positions
to the fixed marked positions. The remaining slots may permute freely. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} {h k s : ℕ}

abbrev Choices (h k : ℕ) := (Fin h ↪ Fin k) × (Fin h ↪ Fin k)

def shift (e : Fin h ⊕ Fin s ≃ Fin k) (p : Fin h ↪ Fin k) : Perm (Fin k) :=
  (Perm.exists_extending_pair p (e ∘ Sum.inl) p.injective
    (e.injective.comp Sum.inl_injective)).choose

theorem shift_apply (e : Fin h ⊕ Fin s ≃ Fin k) (p : Fin h ↪ Fin k) (i : Fin h) :
    shift e p (p i) = e (.inl i) :=
  (Perm.exists_extending_pair p (e ∘ Sum.inl) p.injective
    (e.injective.comp Sum.inl_injective)).choose_spec i

def move (e : Fin h ⊕ Fin s ≃ Fin k) (p : Choices h k) : Perm (Fin (k+k)) :=
  finSumFinEquiv.permCongr ((shift e p.1).sumCongr (shift e p.2))

theorem move_place (e : Fin h ⊕ Fin s ≃ Fin k) (p : Choices h k)
    {U : Tape I k → ℝ} (hu : Invariant U) (y : Tape I (k+k)) :
    place U finSumFinEquiv (y ∘ move e p) = place U finSumFinEquiv y := by
  have hl : (y ∘ move e p) ∘ finSumFinEquiv ∘ Sum.inl =
      (y ∘ finSumFinEquiv ∘ Sum.inl) ∘ shift e p.1 := by
    funext i
    simp only [Function.comp_apply,move,Equiv.permCongr_apply,Equiv.symm_apply_apply,
      Equiv.sumCongr_apply,Sum.map_inl]
  have hr : (y ∘ move e p) ∘ finSumFinEquiv ∘ Sum.inr =
      (y ∘ finSumFinEquiv ∘ Sum.inr) ∘ shift e p.2 := by
    funext i
    simp only [Function.comp_apply,move,Equiv.permCongr_apply,Equiv.symm_apply_apply,
      Equiv.sumCongr_apply,Sum.map_inr]
  change U ((y ∘ move e p) ∘ finSumFinEquiv ∘ Sum.inl) *
    U ((y ∘ move e p) ∘ finSumFinEquiv ∘ Sum.inr) = _
  rw [hl,hr,hu,hu]
  rfl

def encode (e : Fin h ⊕ Fin s ≃ Fin k) (p : Choices h k × Perm (Fin (s+s))) :
    Perm (Fin (k+k)) :=
  (move e p.1).trans (onTail (cross e) p.2)

theorem decode (e : Fin h ⊕ Fin s ≃ Fin k) (p : Choices h k) (σ : Perm (Fin (s+s)))
    (i : Fin h ⊕ Fin h) :
    encode e (p,σ) (finSumFinEquiv (Sum.map p.1 p.2 i)) = cross e (.inl i) := by
  have hh : move e p (finSumFinEquiv (Sum.map p.1 p.2 i)) = cross e (.inl i) := by
    rw [move,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    cases i <;> simp [shift_apply,cross]
  rw [encode,Equiv.trans_apply,hh,tail_left]

theorem encode_inj (e : Fin h ⊕ Fin s ≃ Fin k) : Function.Injective (encode e) := by
  rintro ⟨p,σ⟩ ⟨q,τ⟩ he
  have hh (i : Fin h ⊕ Fin h) : Sum.map p.1 p.2 i = Sum.map q.1 q.2 i := by
    apply finSumFinEquiv.injective
    apply (encode e (q,τ)).injective
    exact (DFunLike.congr_fun he.symm _).trans ((decode e p σ i).trans (decode e q τ i).symm)
  have hp : p = q := by
    apply Prod.ext
    · exact DFunLike.ext _ _ fun i => Sum.inl.inj (hh (.inl i))
    exact DFunLike.ext _ _ fun i => Sum.inr.inj (hh (.inr i))
  subst q
  have hs : σ = τ := by
    apply tail_inj (cross e)
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := (move e p).surjective i
    exact DFunLike.congr_fun he j
  rw [hs]

end LogRank.Square.Fast.DoubleMark
