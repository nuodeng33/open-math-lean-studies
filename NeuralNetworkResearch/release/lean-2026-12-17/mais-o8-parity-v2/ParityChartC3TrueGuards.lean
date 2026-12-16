import ParityChartC2Guard

/-! # The literal two half-step guards in Appendix C.2 and C.3. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

attribute [local irreducible] pattern live
set_option maxRecDepth 4096

def physicalGuards {ι : Type} (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (mask : ι → Choice) (a : ι) (z : Box) : Prop :=
  (∀ i : Site, H i=0 → (i∈pattern (mask a) ↔ 0<g (planeH b z.2.2) i)) ∧
  (∀ i : Site, H i=0 →
    0<g (planeH b (guardNumerator η b (mask a) 1 z)) i)

theorem mask_members_eq {U : Hidden3} {m : Choice}
    (hreg : ∀ i : Site, H i ≠ 0 → (0 < g U i ↔ 0 < H i)) :
    live L U=pattern m ↔ ∀ i : Site, H i=0 → (i∈pattern m ↔ 0 < g U i) := by
  rw [Finset.ext_iff]
  constructor
  · intro h i hi
    rw [←mem_live]
    exact (h i).symm
  · intro h i
    by_cases hi : H i=0
    · rw [mem_live]
      exact (h i hi).symm
    · rw [mem_live,pattern_iff]
      simpa only [hi,false_and,or_false] using hreg i hi

theorem signedRow_tie_test {η σ : ℝ} (hη : 0<η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    {z : Box} (hr : 0<z.1) {i : Site} (hi : H i=0) :
    0 < g (signedRow η b σ z).2 i ↔ 0 < g (planeH b z.2.2) i := by
  have hg : rayGate η z.2.1 i=0 := by
    rw [rayGate,terminal,ray_height,hi,Int.cast_zero,mul_zero]
  rw [signedRow_gate,hg,zero_add,transverseGate,←mul_assoc]
  exact mul_pos_iff_of_pos_left (mul_pos hr (side_pos hη))

theorem full_has_tie {i : Site} (hi : H i=0) : i∈pattern Length827Bridge.full :=
  pattern_iff.mpr (.inr ⟨hi,rfl⟩)

theorem physicalGuards_iff_masks {ι : Type} {η : ℝ} (hη : 0<η)
    (b : OrthonormalBasis (Fin 3) ℝ E3) (mask : ι → Choice) (a : ι)
    {z : Box} (hr : 0<z.1) (hq : rate η b (mask a) 1 z ≠ 0)
    (hN₁ : ∀ i : Site, H i ≠ 0 → (0<g (signedRow η b 1 z).2 i ↔ 0<H i))
    (hN₂ : ∀ i : Site, H i ≠ 0 →
      (0<g (signedRow η b (-1) (orthoStep η b (mask a) 1 z)).2 i ↔ 0<H i)) :
    physicalGuards η b mask a z ↔ live L (signedRow η b 1 z).2=pattern (mask a) ∧
      live L (signedRow η b (-1) (orthoStep η b (mask a) 1 z)).2=pattern Length827Bridge.full := by
  rw [physicalGuards,mask_members_eq hN₁,mask_members_eq hN₂]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun i hi => (h₁ i hi).trans (signedRow_tie_test hη b hr hi).symm,?_⟩
    intro i hi
    refine iff_of_true (full_has_tie hi) ?_
    have ht := orthoStep_tied_guard hη b (mask a) 1 hr hi hq
    rw [mem_live] at ht
    exact ht.mpr (h₂ i hi)
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun i hi => (h₁ i hi).trans (signedRow_tie_test hη b hr hi),?_⟩
    intro i hi
    have ht := orthoStep_tied_guard hη b (mask a) 1 hr hi hq
    rw [mem_live] at ht
    exact ht.mp ((h₂ i hi).mp (full_has_tie hi))

#print axioms physicalGuards_iff_masks


end MAIS.CoinLine.ParityChart
