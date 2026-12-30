import LoomRule
namespace Sections
open Module Submodule
noncomputable section
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
variable {W Y H : Type*} [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [AddCommGroup H] [Module K H]
variable (b : V →ₗ[K] W →ₗ[K] H) (c : U →ₗ[K] Y →ₗ[K] H)
variable [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K U] [FiniteDimensional K Y]

omit [FiniteDimensional K U] in
theorem same_size {T : Submodule K V} (e : V ≃ₗ[K] U) :
    finrank K (T.map e.toLinearMap) = finrank K T := by
  have h := map_rank e.toLinearMap T
  rw [LinearEquiv.ker,inf_bot_eq,finrank_bot,add_zero] at h
  exact h

omit [FiniteDimensional K U] [FiniteDimensional K Y] in
theorem change_one (e : V ≃ₗ[K] U) (g : W ≃ₗ[K] Y)
    (he : ∀ x y, b x y = c (e x) (g y)) (t s : ℕ) (h : hit b t s) : hit c t s := by
  obtain ⟨T,S,h0,rfl,rfl⟩ := h
  refine ⟨T.map e.toLinearMap,S.map g.toLinearMap,?_,same_size e,same_size g⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (he x y).symm.trans (h0 x hx y hy)

theorem change_two (e : V ≃ₗ[K] U) (g : W ≃ₗ[K] Y)
    (he : ∀ x y, b x y = c (e x) (g y)) (t s : ℕ) : hit b t s ↔ hit c t s := by
  refine ⟨change_one b c e g he _ _,change_one c b e.symm g.symm ?_ _ _⟩
  intro x y
  rw [he,e.apply_symm_apply,g.apply_symm_apply]

end
end Sections
