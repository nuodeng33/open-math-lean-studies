import SkewTopBase

namespace SkewTop

open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

theorem choose_pair (h : Skew B) (hV : 0 < finrank ℚ V) :
    ∃ x y, B x y = 1 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hz : ¬ ∀ y, B x y = 0 := fun hh => hx (h.left x hh)
  obtain ⟨y,hy⟩ := not_forall.mp hz
  refine ⟨x, (B x y)⁻¹ • y, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]

noncomputable def two (B : Form V) (x y : V) := (B x).prod (B y)
noncomputable abbrev rest (B : Form V) (x y : V) := LinearMap.ker (two B x y)

theorem vanish {x y : V} (z : rest B x y) :
    B x z = 0 ∧ B y z = 0 := by
  have ht : (B x z, B y z) = (0,0) := z.property
  exact Prod.mk.inj ht

theorem room [FiniteDimensional ℚ V] (x y : V) :
    finrank ℚ V ≤ finrank ℚ (rest B x y) + 2 := by
  have hu := LinearMap.finrank_range_add_finrank_ker (two B x y)
  have hw := (LinearMap.range (two B x y)).finrank_le
  simp only [finrank_prod, finrank_self] at hw
  unfold rest
  omega

end SkewTop
