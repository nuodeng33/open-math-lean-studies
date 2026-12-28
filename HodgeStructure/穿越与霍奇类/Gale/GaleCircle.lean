import GaleTable

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


/-- With just one parameter, every positive crossing has a negative partner. -/
theorem paired (n : ℕ) (B : Block) (hc : B.size = 2*n+2)
    (hs : B.drift = 0)
    (ht : ∀ z, (∀ a, center (row (B.shift a) (B.speed a) z) ≠ 1/2) →
        B.total z = (n:ℝ)+1) (z : C) :
    (B.positive z).card = (B.negative z).card := by
  have hg : ∀ᵐ t : C, ∀ a, center (row (B.shift a) (B.speed a) t) ≠ 1/2 := by
    refine eventually_all.mpr ?_
    intro a
    have hz := (row_preserves (B.shift a) (B.active a)).quasiMeasurePreserving.ae ae_away
    exact hz
  have hb : B.simple := by
    unfold Block.simple
    filter_upwards [hg] with t h
    have he := ht t h
    rw [Block.total_eq,hc] at he
    push_cast at he
    rw [ite_eq_left hs]
    linarith
  simpa [hs] using B.after_cancel hb hs.ge z

/-- Shifting an entry by minus a half makes height the positive representative. -/
theorem represents (x : C) :
    let y := height (x - ((1/2 : ℝ) : C))
    0 < y ∧ y ≤ 1 ∧ (y : C) = x := by
  dsimp [height]
  obtain ⟨ha,hb⟩ := center_bounds (x - ((1/2 : ℝ) : C))
  refine ⟨by linarith,by linarith,?_⟩
  rw [coe_center, sub_add_cancel]

theorem wall (x : C) : center x = 1/2 ↔ x = ((1/2 : ℝ) : C) := by
  constructor
  · intro he
    rw [← coe_center x, he]
  · intro he
    rw [he]
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq
      (show (1/2 : ℝ) ∈ Ioc (-1/2) (-1/2+1) by constructor <;> norm_num))

end GaleCharge
