module

public import LogRank.ExchangeInsert

/-! The two distinct insertion positions have a common block expansion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}


omit [Fintype B] [Fintype J] in
theorem split_change (b : B) (j k : J) (w : Rest b J) :
    changeAt b (j,(Equiv.funSplitAt b J).symm (k,w)) =
      (k,(Equiv.funSplitAt b J).symm (j,w)) := by
  let x := (Equiv.funSplitAt b J).symm (k,w)
  have he : Equiv.funSplitAt b J x = (k,w) := Equiv.apply_symm_apply _ _
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  refine Prod.ext h₁ ?_
  change Function.update x b j = _
  apply (Equiv.funSplitAt b J).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (Function.update_self ..) ?_
  exact (show (Equiv.funSplitAt b J (Function.update x b j)).2 =
      (Equiv.funSplitAt b J x).2 from funext fun a => Function.update_of_ne a.property _ _).trans
    h₂

theorem mixed_one (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ)
    (a : A) (b : B) :
    emit C p a ⬝ᵥ pull (some b) (emit C p a) = ∑ w, crossed C a (keep p b w) := by
  let q := emit C p a
  let T (j : J) (z : B → J) :=
    ∑ i, q ((j,z),i) * q (changeAt b (j,z),i)
  change (∑ i, q i * pull (some b) q i) = _
  rw [Fintype.sum_prod_type]
  change (∑ u : J × (B → J), T u.1 u.2) = _
  rw [Fintype.sum_prod_type]
  have hs (j : J) :
      (∑ z, T j z) = ∑ w : Rest b J, ∑ k, T j ((Equiv.funSplitAt b J).symm (k,w)) := by
    rw [← Equiv.sum_comp (Equiv.funSplitAt b J).symm (T j),Fintype.sum_prod_type,sum_comm]
  simp only [hs]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm]
  simp only [T,split_change]
  rfl

end LogRank.Exchange
