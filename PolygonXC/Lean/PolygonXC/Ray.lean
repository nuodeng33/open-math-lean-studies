module

public import PolygonXC.Residual
import Mathlib.Data.Finset.Max

/-! A one-parameter family of nonnegative vectors needs only one more ray
    when the initial vector is already in the dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Blocks

open Share

/-- If a direction has a negative coordinate, the furthest feasible point
    is determined by one of the finitely many coordinate constraints.
    Otherwise the direction itself is a nonnegative ray. -/
theorem extend_ray {J : Type} [Fintype J] (a b : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ t : ℝ, 0 ≤ t → (∀ j, 0 ≤ a j + t * b j) →
      ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ j, a j + t * b j = c * a j + d * w j := by
  classical
  let A := Finset.univ.filter fun j => b j < 0
  have hm (j : J) : j ∈ A ↔ b j < 0 :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  by_cases hn : A.Nonempty
  · obtain ⟨i,hi,hmin⟩ := A.exists_min_image (fun j => a j / -b j) hn
    let r := a i / -b i
    have hbi := neg_pos.mpr ((hm i).mp hi)
    have hr : 0 ≤ r := div_nonneg (ha i) hbi.le
    refine ⟨fun j => a j + r * b j, ?_, fun t ht h => ?_⟩
    · intro j
      rcases le_or_gt 0 (b j) with hb | hb
      · exact add_nonneg (ha j) (mul_nonneg hr hb)
      have hle : r * -b j ≤ a j :=
        (le_div_iff₀ (neg_pos.mpr hb)).mp (hmin j ((hm j).mpr hb))
      dsimp only
      linarith only [hle]
    · have htr : t ≤ r := (le_div_iff₀ hbi).mpr (by linarith only [h i])
      rcases hr.eq_or_lt with he | hp
      · have ht0 : t = 0 := ht.antisymm' (htr.trans_eq he.symm)
        exact ⟨1,0,zero_le_one,le_rfl,fun j => by simp [ht0]⟩
      · refine ⟨1 - t / r, t / r, sub_nonneg.mpr ((div_le_one hp).mpr htr),
          div_nonneg ht hr, fun j => ?_⟩
        dsimp only
        field_simp
        ring
  · exact ⟨b, fun j => le_of_not_gt (fun hj => hn ⟨j,(hm j).mpr hj⟩),
      fun t ht _ => ⟨1,t,zero_le_one,ht,fun j => by rw [one_mul]⟩⟩

/-- Combine two represented columns in one dictionary. -/
theorem combine {J G : Type} [Fintype G] {D : Dictionary J G}
    {f g : J → ℝ} (hf : D.Represents f) (hg : D.Represents g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    D.Represents (fun i => a * f i + b * g i) := by
  obtain ⟨c,hc,ef⟩ := hf
  obtain ⟨d,hd,eg⟩ := hg
  refine ⟨fun k => a * c k + b * d k,
    fun k => add_nonneg (mul_nonneg ha (hc k)) (mul_nonneg hb (hd k)), fun i => ?_⟩
  dsimp only
  rw [ef,eg,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem single {J G : Type} [Fintype G] (D : Dictionary J G) (g : G) :
    D.Represents (fun i => D.row i g) := by
  classical
  refine ⟨fun k => if k = g then 1 else 0, ?_, ?_⟩
  · intro k
    dsimp only
    split <;> simp
  · intro i
    simp [mul_ite]

end PolygonXC.Blocks
