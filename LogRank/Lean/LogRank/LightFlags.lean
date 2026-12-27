module

public import LogRank.FlagBound

/-!
The exceptional space has to contain all controlled old directions.
One such space, shared over an entire family of flags, controls
losses on the other side.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Module Exceptional Relations
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {S U V B : Space X} {H : ℕ}

theorem includes_old (hp : 1 ≤ H)
    (he : ∀ U ≤ V, 0 < dim U → B ⊓ U = ⊥ → Encoded U H →
      H*(dim V*dim U) < H*extra V S U + dim V*dim U) :
    V ⊓ S ≤ B := by
  intro w hw
  by_contra hh
  have hw' : w ≠ 0 := fun h => hh (h.symm ▸ B.zero_mem)
  let T := Submodule.span ℝ {w}
  have hu : T ≤ V ⊓ S := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
  have h₁ : dim T = 1 := finrank_span_singleton hw'
  have hd : B ⊓ T = ⊥ := ((Submodule.disjoint_span_singleton' hw').mpr hh).eq_bot
  have h := he T (hu.trans inf_le_left) (by omega) hd (Encoded.of_dim (by omega))
  have hv : V*T ≤ overhead V S := prod_le le_sup_left (hu.trans inf_le_right)
  rw [extra,sup_eq_left.mpr hv,Nat.sub_self,mul_zero,zero_add] at h
  exact h.not_ge (Nat.le_mul_of_pos_left _ hp)

def Light (f : X → Y → Bool) (S : Space X) (H : ℕ) : Prop :=
  ∃ B ≤ columns f, columns f ⊓ S ≤ B ∧ H*dim B < (bitMatrix f).rank ∧
    ∀ U ≤ columns f, 0 < dim U → B ⊓ U = ⊥ → Encoded U H →
      ∀ P ≤ columns f ⊓ S,
        H*(2*(loss (cut f P) (cut f (P ⊔ U)) + dim P * dim U) + dim U*(dim U-1)) <
          2*(bitMatrix f).rank * dim U

theorem light_of_outside (ho : Outside (columns f) S H) (hh : 1 ≤ H)
    (h₁ : 1 ≤ S) : Light f S H := by
  obtain ⟨B,hb,hsize,he⟩ := ho
  have hi := includes_old hh he
  rw [dim_columns] at hsize
  refine ⟨B,hb,hi,hsize,fun U hu hp hd hc P hP => ?_⟩
  have ht : P ⊓ U = ⊥ := le_bot_iff.mp
    ((inf_le_inf_right _ (hP.trans hi)).trans hd.le)
  exact flag_cost (hP.trans inf_le_left) hu ht (hP.trans inf_le_right) h₁ hp
    (he U hu hp hd hc)

/-- The condition is inherited on *every* dense full-rank strip
of a joint obstruction, with any encoded control space. -/
theorem light_on_strip (hj : Joint f H) (hh : 1 ≤ H) {F : Finset X}
    (hf : F.Nonempty) (hd : Fintype.card X ≤ 2^H*F.card)
    (hr : (bitMatrix (strip f F)).rank = (bitMatrix f).rank)
    {T : Space ↥F} (ht : Encoded T H) (h₁ : 1 ≤ T) : Light (strip f F) T H := by
  apply light_of_outside _ hh h₁
  by_contra hn
  exact hj.2.1 ⟨F,hf,hd,hr,T,ht,h₁,hn⟩

end LogRank.Paired
