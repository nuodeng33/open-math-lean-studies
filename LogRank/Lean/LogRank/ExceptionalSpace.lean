module

public import LogRank.SpaceCalculus

/-! Simultaneous control of exceptional subspaces. The cost of adjoining
a block is measured modulo the seed, even when the restriction map on
the original multipliers has a kernel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Exceptional

open ProductGrowth

variable {X T : Type} [Fintype X] [Fintype T] {p : ℕ}

def layer (l : T → X) (S : Space T) (U : Space X) := S ⊔ pull l U * S

def saves (l : T → X) (S : Space T) (p : ℕ) (U : Space X) : Prop :=
  p * dim (layer l S U) + dim U * dim S ≤ p * (dim S + dim U * dim S)

omit [Fintype X] in
theorem layer_sum (l : T → X) (S : Space T) (U W : Space X) :
    dim (layer l S (U ⊔ W)) + dim S ≤ dim (layer l S U) + dim (layer l S W) := by
  have he : layer l S (U ⊔ W) = layer l S U ⊔ layer l S W := by
    unfold layer
    rw [pull_sup,Submodule.sup_mul]
    rw [sup_sup_sup_comm S (pull l U*S) S (pull l W*S),sup_idem]
  have hi : S ≤ layer l S U ⊓ layer l S W := le_inf le_sup_left le_sup_left
  rw [he]
  exact (Nat.add_le_add_left (ProductGrowth.mono hi) _).trans_eq (plus _ _)

theorem saves.union {l : T → X} {S : Space T} {U W : Space X}
    (h : saves l S p U) (h' : saves l S p W) (hd : U ⊓ W = ⊥) :
    saves l S p (U ⊔ W) := by
  have he := plus U W
  rw [hd,dim_bot,add_zero] at he
  have ht := Nat.mul_le_mul_left p (layer_sum l S U W)
  unfold saves at *
  rw [he,Nat.add_mul]
  simp only [Nat.mul_add] at *
  omega

theorem saves.account {l : T → X} {S : Space T} {B V : Space X}
    (h : saves l S p B) (hb : B ≤ V) :
    p * dim (pull l V * S) + dim B * dim S ≤ p * (dim S + dim V * dim S) := by
  obtain ⟨W,hw,he⟩ := difference hb
  have hl : pull l V*S ≤ layer l S B ⊔ pull l W*S := by
    rw [← hw,pull_sup,Submodule.sup_mul]
    exact sup_le_sup le_sup_right le_rfl
  have ht := (ProductGrowth.mono hl).trans ((dim_sup _ _).trans (Nat.add_le_add_left
    ((dim_mul _ _).trans (Nat.mul_le_mul_right _ (dim_pull l W))) _))
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)
  rw [← he,Nat.add_mul]
  unfold saves at h
  simp only [Nat.mul_add] at h ⊢
  omega

theorem maximum (l : T → X) (S : Space T) (V : Space X) (p : ℕ) :
    ∃ B ≤ V, saves l S p B ∧
      ∀ U ≤ V, 0 < dim U → B ⊓ U = ⊥ → ¬ saves l S p U := by
  classical
  let P (n : ℕ) := ∃ B ≤ V, dim B = n ∧ saves l S p B
  have hz : P 0 := by
    refine ⟨⊥,bot_le,dim_bot,?_⟩
    simp [saves,layer,pull,dim_bot,Submodule.bot_mul]
  obtain ⟨B,hB,hk,h⟩ := Nat.findGreatest_spec (Nat.zero_le (dim V)) hz
  refine ⟨B,hB,h,fun U hu hp hd hw => ?_⟩
  have hh := Nat.le_findGreatest (ProductGrowth.mono (sup_le hB hu))
    (show P (dim (B ⊔ U)) from ⟨_,sup_le hB hu,rfl,h.union hw hd⟩)
  have he := plus B U
  rw [hd,dim_bot] at he
  omega

end LogRank.Exceptional
