module

public import RankCompetition.NR01.ShadowSides

/-!
# Exact nonnegative rank of the regular 42-gon
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd

/-- Every vertex of the lift is selected by a distinct polygon vertex. -/
theorem Pair.wheel (p : Pair 42 10) (F : Slice.FiveSlice p.dir p.base) :
    Nonempty (Slice.Wheel p.dir p.base) := by
  obtain ⟨e,he⟩ := p.representatives (by decide)
  have hfull : (univ.image e) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injective _ e.injective,card_univ,card_univ,F.full.size,Fintype.card_fin]
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨j,_,hj⟩ := mem_image.mp (show x ∈ univ.image e by rw [hfull]; simp)
    exact ⟨j,hj⟩
  let E : Fin 42 ≃ Slice.Points p.dir p.base := Equiv.ofBijective e ⟨e.injective,hs⟩
  refine ⟨⟨E.symm,p.project,?_⟩⟩
  intro x
  obtain ⟨j,rfl⟩ := E.surjective x
  rw [E.symm_apply_apply]
  exact he j

/-- Every real nonnegative factorization of the regular 42-gon slack
matrix has width at least eleven. -/
theorem lower_42 {r : ℕ} (h : Factors (slack 42) r) : 11 ≤ r := by
  by_contra! hr
  obtain ⟨p,hp⟩ := five_dimensional_necessary (by decide : 41 ≤ 42)
    (h.pad (s := 10) (by omega))
  let F : Slice.FiveSlice p.dir p.base :=
    ⟨hp,p.no_ray (by decide),Fintype.card_fin 10,
      fun x => Classical.choice (hp.stars (p.no_ray (by decide)) x)⟩
  obtain ⟨M,_⟩ := p.circular_picture F (by decide)
  obtain ⟨C⟩ := p.wheel F
  exact F.wheel_impossible M C

theorem exact_42 : Exact 42 11 := by
  have hu := upper 42 (by decide)
  rw [show prediction 42 = 11 by decide] at hu
  exact ⟨hu,fun _ h => lower_42 h⟩

end RankCompetition.NR01.Odd
