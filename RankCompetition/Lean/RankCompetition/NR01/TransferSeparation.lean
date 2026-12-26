module

public import RankCompetition.NR01.TransferCost
public import RankCompetition.NR01.TransferAlphabet

/-! Equal symbols force equal projected points. A switch between
coincident rays preserves the relevant interactions even when the
corresponding lifts have different amplitudes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice Quadratic

variable {n r : ℕ} [NeZero n] {p : Pair n r} {S : Finset (Finset (Fin r))}

namespace SimplexBlocks

variable (hs : SimplexBlocks p S) (x : LiftVertices p)
  {y z : LiftVertices p}

lemma match_ray (hm : hs.message (hs.pointSymbol x) y = hs.message (hs.pointSymbol x) z)
    {i} (hi : hs.rayWeight x y i ≠ 0) :
    ∃ j, hs.rayWeight x z j ≠ 0 ∧ hs.owner i = hs.owner j ∧
      hs.ax x i = hs.ax x j ∧ hs.bx x i = hs.bx x j := by
  obtain ⟨j,hj,he,h⟩ := hs.same_message _ hm ((hs.weight_ne x y i).mp hi)
  exact ⟨j,(hs.weight_ne x z j).mpr hj,he,Prod.mk.inj h⟩

lemma related_cross (hm : hs.message (hs.pointSymbol x) y = hs.message (hs.pointSymbol x) z) :
    relates (hs.ax x) (hs.rate x) (hs.rayWeight x y) (hs.rayWeight x z) := by
  intro i hi ha
  obtain ⟨j,hj,he,h,_⟩ := hs.match_ray x hm hi
  simp_rw [hs.rate_eq x he]
  exact hs.related x z j hj (h ▸ ha)

lemma cost_cross (hn : 3 ≤ n) (hu : UnitStar p x) (hy : deficit p y = 0) (hz : deficit p z = 0)
    (hm : hs.message (hs.pointSymbol x) y = hs.message (hs.pointSymbol x) z)
    (i j) (hi : hs.rayWeight x y i ≠ 0) (hj : hs.rayWeight x z j ≠ 0) :
    hs.cost x i j = 0 := by
  obtain ⟨k,hk,hik,hik₁,hik₂⟩ := hs.match_ray x hm hi
  obtain ⟨l,hl,hjl,hjl₁,hjl₂⟩ := hs.match_ray x hm.symm hj
  have he : hs.cost x i j + hs.cost x k l = hs.cost x i l + hs.cost x k j := by
    simp only [cost,interaction,hik₁,hik₂,hjl₁,hjl₂,hs.rate_eq x hik,hs.rate_eq x hjl]
    ring
  rw [hs.cost_vanish x hn hu hy hi hl,hs.cost_vanish x hn hu hz hk hj,add_zero] at he
  by_cases h : hs.owner i = hs.owner j
  · have hkj := hs.owner_unique x z (hik.symm.trans h) hk hj
    have hli := hs.owner_unique x y (hjl.symm.trans h.symm) hl hi
    rw [hkj,hli,hs.cost_symm x j i] at he
    linarith
  have h' : hs.owner k ≠ hs.owner l := fun e => h (hik.trans (e.trans hjl.symm))
  exact (add_eq_zero_iff_of_nonneg (hs.cost_nonneg x hn hu h)
    (hs.cost_nonneg x hn hu h')).mp he |>.1

lemma separates (hn : 3 ≤ n) (hu : UnitStar p x) : hs.Separates (hs.pointSymbol x) := by
  intro y z hy hz hm
  have he := interaction_eq (hs.related_cross x hm) (hs.related_cross x hm.symm)
    (hs.cost_cross x hn hu hy hz hm)
  rw [hs.sum_ax,hs.sum_ax,hs.sum_bx,hs.sum_bx] at he
  have h₁ := (coord_deficit hu.center y).trans hy
  have h₂ := (coord_deficit hu.center z).trans hz
  have hdist : (coordA p x y - coordA p x z)^2 + (coordB p x y - coordB p x z)^2 = 0 := by
    linear_combination 2 * he - h₁ - h₂
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hdist
  exact coord_same hu.center (sub_eq_zero.mp (sq_eq_zero_iff.mp ha))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hb))

end SimplexBlocks
end RankCompetition.NR01.Transfer
