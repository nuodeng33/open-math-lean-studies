module

public import RankCompetition.NR01.GaleFlagDiagram

/-!
# A three-coordinate interpolation argument
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Diagram

variable {α β : Type*} (D : Diagram α β)

structure Local (z l r : β) (x y : α) : Prop where
  atLeft : D.S x l = 0
  atCenter : D.S x z = 0
  edge : D.S y z = 0
  atRight : D.S y r = 0
  low : 0 < D.S y l
  high : 0 < D.S x r

def tests (z l r : β) : D.plane →ₗ[ℝ] (Fin 3 → ℝ) :=
  (LinearMap.pi fun i : Fin 3 =>
    (LinearMap.proj (![z,l,r] i) : (β → ℝ) →ₗ[ℝ] ℝ)).comp D.plane.subtype

namespace Local

variable {D : Diagram α β} {z l r : β} {x y a : α}

theorem onto (h : D.Local z l r x y) (ha : 0 < D.S a z) :
    Function.Surjective (D.tests z l r) := by
  intro w
  let t := w 0 / D.S a z
  let u := (w 1 - t * D.S a l) / D.S y l
  let v := (w 2 - t * D.S a r) / D.S x r
  let f := t • D.S a + u • D.S y + v • D.S x
  have hf : f ∈ D.plane := D.plane.add_mem (D.plane.add_mem
    (D.plane.smul_mem _ (D.mem _)) (D.plane.smul_mem _ (D.mem _))) (D.plane.smul_mem _ (D.mem _))
  refine ⟨⟨f,hf⟩,?_⟩
  funext i
  change f (![z,l,r] i) = w i
  fin_cases i
  · change t * D.S a z + u * D.S y z + v * D.S x z = w 0
    rw [h.atCenter,h.edge,mul_zero,mul_zero,add_zero,add_zero]
    exact div_mul_cancel₀ _ ha.ne'
  · change t * D.S a l + u * D.S y l + v * D.S x l = w 1
    rw [h.atLeft,mul_zero,add_zero,show u * D.S y l = _ from div_mul_cancel₀ _ h.low.ne']
    ring
  change t * D.S a r + u * D.S y r + v * D.S x r = w 2
  rw [h.atRight,mul_zero,add_zero,show v * D.S x r = _ from div_mul_cancel₀ _ h.high.ne']
  ring

theorem nonpositive [Fintype β] (h : D.Local z l r x y) (ha : 0 < D.S a z)
    {f : β → ℝ} (hf : f ∈ D.plane) (hz : f z = 0)
    (hl : f l ≤ 0) (hr : f r ≤ 0) (w : β) : f w ≤ 0 := by
  have hs := h.onto ha
  have hd : finrank ℝ D.plane = finrank ℝ (Fin 3 → ℝ) := by
    apply le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective hs)
    rw [finrank_pi,Fintype.card_fin]
    exact D.rank
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  let u := f l / D.S y l
  let v := f r / D.S x r
  let g := u • D.S y + v • D.S x
  have hg : g ∈ D.plane := D.plane.add_mem (D.plane.smul_mem _ (D.mem _))
    (D.plane.smul_mem _ (D.mem _))
  have he : f = g := by
    suffices hh : (⟨f,hf⟩ : D.plane) = ⟨g,hg⟩ from congrArg Subtype.val hh
    apply hi
    funext i
    change f (![z,l,r] i) = g (![z,l,r] i)
    fin_cases i
    · change f z = u * D.S y z + v * D.S x z
      rw [hz,h.atCenter,h.edge,mul_zero,mul_zero,add_zero]
    · change f l = u * D.S y l + v * D.S x l
      rw [h.atLeft,mul_zero,add_zero]
      exact (div_mul_cancel₀ _ h.low.ne').symm
    change f r = u * D.S y r + v * D.S x r
    rw [h.atRight,mul_zero,zero_add]
    exact (div_mul_cancel₀ _ h.high.ne').symm
  rw [he]
  exact add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hl h.low.le) (D.nn _ _))
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hr h.high.le) (D.nn _ _))

end Local


end Diagram

end RankCompetition.NR01.Gale.Flag
