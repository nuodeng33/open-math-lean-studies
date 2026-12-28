module

public import LogRank.SpreadMinimum

/-! A finite-law entropic inverse theorem, in the Gowers–Green–Manners–Tao formulation up to constants. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

/-- A law with zero self-distance within controlled distance of the original
law. The coefficient 257 is chosen to simplify the decrement. -/
theorem inverse (ht : Binary G) (p : Law G) :
    ∃ q : Law G, R q q = 0 ∧ R p q ≤ 257 * R p p := by
  obtain ⟨x,y,h⟩ := minimum p
  have hs : Stable x y := by
    intro u v
    have hm := h u v
    simp only [potential] at hm
    linarith only [hm,triangle ht u x p,triangle ht v y p]
  have hz := hs.zero ht
  have hm := h p p
  simp only [potential,hz] at hm
  have he := triangle ht x y p
  have hf := triangle ht y x p
  rw [R_comm y x] at hf
  refine ⟨x,le_antisymm ?_ (R_nonneg _ _),?_⟩
  · linarith only [self_le ht x y,hz]
  rw [R_comm p x]
  linarith only [he,hf,hm,hz]

theorem translates_equal {q : Law G} (h : R q q = 0) {x : G} (hx : 0 < q.val x) :
    law q (x + ·) = plus q q := by
  rw [plus_eq]
  apply mix_eq _ hx
  have he (z : G) : H (law q (z + ·)) = H q := H_inj _ (add_right_injective _)
  simp_rw [he]
  rw [E_const,← plus_eq]
  rw [R] at h
  linarith only [h]

theorem invariant (ht : Binary G) {q : Law G} (h : R q q = 0) {x y : G}
    (hx : 0 < q.val x) (hy : 0 < q.val y) (z : G) :
    q.val (x+(y+z)) = q.val z := by
  have hxy : law q (x + ·) = law q (y + ·) :=
    (translates_equal h hx).trans (translates_equal h hy).symm
  have ht' := law_inj (add_right_injective x) q (x+(y+z))
  rw [cancel2 ht,hxy] at ht'
  exact ht'.symm.trans (law_inj (add_right_injective y) q z)

end LogRank.Spread
