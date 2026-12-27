module

public import LogRank.LightFlags

/-!
A pair of consequences for a proposed joint obstruction.
The cost on either side can be tested without finding an exceptional
space. The cuts in the inner existential may vary with the direction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Module Exceptional Relations

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {S : Space X} {H : ℕ}

def charged (f : X → Y → Bool) (S : Space X) (H : ℕ) : Space X :=
  Submodule.span ℝ {w ∈ columns f | ∃ P ≤ columns f ⊓ S,
    (bitMatrix f).rank ≤ H*(dim P +
      loss (cut f P) (cut f (P ⊔ Submodule.span ℝ {w})))}

omit [Fintype Y] in
theorem charged_bound (hl : Light f S H) (hp : 1 ≤ H) :
    H*dim (charged f S H) < (bitMatrix f).rank := by
  obtain ⟨B,_,_,hB,he⟩ := hl
  suffices charged f S H ≤ B from
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (ProductGrowth.mono this)) hB
  apply Submodule.span_le.mpr
  rintro w ⟨hw,P,ht,hr⟩
  by_contra hh
  have hw' : w ≠ 0 := fun h => hh (h.symm ▸ B.zero_mem)
  let U := Submodule.span ℝ {w}
  have hu : U ≤ columns f := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
  have h₁ : dim U = 1 := finrank_span_singleton hw'
  have hd : B ⊓ U = ⊥ := ((Submodule.disjoint_span_singleton' hw').mpr hh).eq_bot
  have h := he U hu (by omega) hd (Encoded.of_dim (by omega)) P ht
  rw [h₁,mul_one,mul_one,Nat.sub_self,mul_zero,add_zero,add_comm (loss _ _),
    Nat.mul_left_comm] at h
  exact (Nat.mul_lt_mul_left (by decide : 0 < 2) |>.mp h).not_ge hr

theorem strip_bound (hj : Joint f H) (hh : 1 ≤ H) {F : Finset X}
    (hf : F.Nonempty) (hd : Fintype.card X ≤ 2^H*F.card)
    (hr : (bitMatrix (strip f F)).rank = (bitMatrix f).rank)
    {T : Space ↥F} (ht : Encoded T H) (h₁ : 1 ≤ T) :
    H*dim (charged (strip f F) T H) < (bitMatrix f).rank := by
  rw [← hr]
  exact charged_bound (light_on_strip hj hh hf hd hr ht h₁) hh

omit [Fintype X] [Fintype Y] in
theorem lower (h : Expanding f H) (hr : 2 ≤ (bitMatrix f).rank) (hp : 2 ≤ H) :
    H*(bitMatrix f).rank < dim (columns f * columns f) := by
  have hd : (bitMatrix f).rank + H ≤ H*dim (columns f) := by
    rw [dim_columns]
    nlinarith
  have he : columns f ≤ filtered f H := by
    have hf : columns f ≤ columns f * filtered f 0 := by
      simpa only [mul_one] using prod_le (le_refl (columns f)) (filtered_unit f 0)
    exact hf.trans ((filtered_step _ _).trans (features_span_mono _ (by omega : 0+1 ≤ H)))
  have hg := h _ le_rfl hd _ he (by rw [dim_columns]; omega)
  rwa [dim_columns] at hg

theorem band (hx : Joint f H) (hy : Joint (Function.swap f) H)
    (hr : 2 ≤ (bitMatrix f).rank) (hp : 2 ≤ H) :
    let r := (bitMatrix f).rank
    let a := dim (columns f * columns f)
    let b := dim (columns (Function.swap f) * columns (Function.swap f))
    H*r < min a b ∧ 2*(a+b) ≤ r*(r+3) := by
  have hy' := lower hy.1 (by rwa [swap_rank]) hp
  rw [swap_rank] at hy'
  exact ⟨lt_min (lower hx.1 hr hp) hy',full_bound f⟩

end LogRank.Paired
