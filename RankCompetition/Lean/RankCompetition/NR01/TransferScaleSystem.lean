module

public import RankCompetition.NR01.TransferScaleLinear

/-! An indexed inhomogeneous system. Each summand may refer
to any variable, including one used at many other entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n : ℕ} {I J L : Type*} [Fintype J] [Fintype L]

theorem system (hn : 0 < n) (A : I → L → ℝ) (b : I → ℝ) (f : I → L → J)
    (ha : ∀ i l, RationalAt n (A i l)) (hb : ∀ i, RationalAt n (b i))
    (x : J → ℝ) (hx : ∀ j, 0 ≤ x j)
    (he : ∀ i, ∑ l, A i l*x (f i l) = b i) :
    ∃ y : J → ℝ, (∀ j, RationalAt n (y j) ∧ Same (x j) (y j)) ∧
      ∀ i, ∑ l, A i l*y (f i l) = b i := by
  let d := Fintype.card (Option J)
  let e : Option J ≃ Fin d := Fintype.equivFin _
  let w : Profile d := fun i => Option.elim (e.symm i) 1 x
  have h₁ : w (e none) = 1 := by simp [w]
  have h₂ (j) : w (e (some j)) = x j := by simp [w]
  have hw (i) : 0 ≤ w i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j
    · rw [h₁]
      norm_num
    rw [h₂]
    exact hx _
  let F : I → Profile d →ₗ[ℝ] ℝ := fun i =>
    (∑ l, (A i l) • (LinearMap.proj (e (some (f i l))) : Profile d →ₗ[ℝ] ℝ)) -
      (b i) • (LinearMap.proj (e none) : Profile d →ₗ[ℝ] ℝ)
  have hf (i y) : F i y = (∑ l, A i l*y (e (some (f i l)))) - b i*y (e none) := by
    simp [F,LinearMap.sum_apply]
  have hk (i) : DefinedForm n (F i) := by
    intro y hy
    rw [hf]
    exact Defined.sub (Defined.total fun l _ => (ha i l).mul (hy _)) ((hb _).mul (hy _))
  have hz (i) : F i w = 0 := by simp only [hf,h₁,h₂,he,mul_one,sub_self]
  obtain ⟨z,ho,hs,ht⟩ := linear_field hn F hk w hw hz
  have hp := hs (e none)
  rw [h₁] at hp
  have ht' := (not_congr hp.2).mpr one_ne_zero
  refine ⟨fun j => z (e (some j))/z (e none),fun j => ⟨rational_div hn (ho _) (ho _),?_⟩,?_⟩
  · have hh := hs (e (some j))
    rw [h₂] at hh
    exact ⟨div_nonneg hh.1 hp.1,by simp [ht',hh.2]⟩
  intro i
  have hh := ht i
  rw [hf,sub_eq_zero] at hh
  simp only [← mul_div_assoc,← Finset.sum_div,hh,mul_div_cancel_right₀ _ ht']

end RankCompetition.NR01.Transfer.Scale
