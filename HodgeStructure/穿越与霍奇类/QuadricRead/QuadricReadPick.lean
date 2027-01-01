import QuadricReadQuotient

noncomputable section

open TensorProduct

namespace QuadricRead

variable {k U V T A B : Type*} [Field k]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
    [Module k U] [Module k V] [Module k T] [Module k A] [Module k B]

variable {Y Z W H : Type*} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [AddCommGroup H] [Module k Y] [Module k Z] [Module k W] [Module k H]

theorem extend_coeff (f : A →ₗ[k] U) (g : A →ₗ[k] T)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ r : U →ₗ[k] T, ∀ x, r (f x) = g x := by
  have hh : f.ker ≤ g.ker := fun x hx => h x hx
  obtain ⟨r,hr⟩ := LinearMap.exists_extend
    ((f.ker.liftQ g hh).comp f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨r,?_⟩
  intro x
  have a := DFunLike.congr_fun hr (⟨f x,x,rfl⟩ : f.range)
  change r (f x) = (f.ker.liftQ g hh)
    (f.quotKerEquivRange.symm ⟨f x,x,rfl⟩) at a
  exact a.trans (congrArg (f.ker.liftQ g hh)
    (f.quotKerEquivRange_symm_apply_image x (show f x ∈ f.range from ⟨x,rfl⟩)))


theorem coeff_exists (δ : A →ₗ[k] T) (t : T) (ht : t ∉ δ.range) :
    ∃ l : T →ₗ[k] k, (∀ a, l (δ a) = 0) ∧ l t = 1 := by
  let f : A × k →ₗ[k] T := δ.comp (LinearMap.fst k A k) +
    (LinearMap.snd k A k).smulRight t
  have hf : ∀ z, f z = 0 → LinearMap.snd k A k z = 0 := by
    rintro ⟨a,c⟩ h
    change δ a + c • t = 0 at h
    change c = 0
    by_contra hc
    apply ht
    refine ⟨c⁻¹ • (-a),?_⟩
    rw [map_smul,map_neg,eq_neg_of_add_eq_zero_left h,neg_neg,inv_smul_smul₀ hc]
  obtain ⟨l,hl⟩ := extend_coeff f (LinearMap.snd k A k) hf
  refine ⟨l,?_,?_⟩
  · intro a
    simpa [f] using hl (a,0)
  · simpa [f] using hl (0,1)

variable {D : U →ₗ[k] V} {δ : A →ₗ[k] T} {ρ : B →ₗ[k] T}
    {d₀ : Y →ₗ[k] Z} {d₁ : Z →ₗ[k] W} {R : B →ₗ[k] H}
    (c : Corner D δ ρ d₀ d₁ R)


theorem has_retraction {t : B} (ht : R t = 0) (hn : ρ t ∉ δ.range) :
    ∃ P : (outQ c).ker →ₗ[k] V ⧸ D.range, Function.LeftInverse P (classSection c ht) := by
  obtain ⟨l,h,hone⟩ := coeff_exists δ (ρ t) hn
  exact ⟨_,split_cohomology c l h ht hone⟩

theorem survives {t : B} (ht : R t = 0) (hn : ρ t ∉ δ.range) :
    Function.Injective (classSection c ht) := by
  obtain ⟨_,h⟩ := has_retraction c ht hn
  exact h.injective

end QuadricRead
