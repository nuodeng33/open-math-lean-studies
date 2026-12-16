import ParityWidth
import Mathlib.Tactic.Ring

/-! Direct Fubini control of projected lengths for all convex pieces,
including arbitrarily thin or singular ones. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {U : ι → Set Point} {P : Set Point} {ρ N : ℝ}

theorem section_fubini (hP : IsCompact P) :
    Integrable (fun x => volume.real (slice P x)) volume ∧
    (∫ x : ℝ, volume.real (slice P x)) = volume.real P := by
  have hi : Integrable (P.indicator (1:Point → ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff hP.measurableSet).mpr (integrableOn_const (C:=(1:ℝ)) hP.measure_lt_top.ne)
  have h (x : ℝ) : volume.real (slice P x) = ∫ y : ℝ, P.indicator (1:Point → ℝ) (x,y) := by
    rw [←integral_indicator_one (slice_closed hP x).measurableSet]
    congr 1
  simp_rw [h]
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm.trans
    (integral_indicator_one hP.measurableSet)⟩

theorem count_projection (hP : IsCompact P) (hh : Convex ℝ P)
    (hU : ∀ i, IsClosed (U i)) (hr : 0 < ρ) (hN : 0 ≤ N) (hm : localCount U ρ N) :
    (∑ i, volume.real (Prod.fst '' (P ∩ U i))) ≤
      N*volume.real (Prod.fst '' P) + ((Fintype.card ι:ℝ)/ρ) * volume.real P := by
  obtain ⟨hsl,hsi⟩ := section_fubini hP
  have hq (i : ι) := (hP.inter_right (hU i)).image continuous_fst
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable ((Prod.fst '' (P ∩ U i)).indicator (1:ℝ → ℝ)) volume :=
    (integrable_indicator_iff (hq i).measurableSet).mpr (integrableOn_const (C:=(1:ℝ)) (hq i).measure_lt_top.ne)
  have hf : Integrable ((Prod.fst '' P).indicator (1:ℝ → ℝ)) volume :=
    (integrable_indicator_iff (hP.image continuous_fst).measurableSet).mpr
      (integrableOn_const (C:=(1:ℝ)) (hP.image continuous_fst).measure_lt_top.ne)
  have h1 := hf.const_mul N
  have h2 := hsl.const_mul ((Fintype.card ι:ℝ)/ρ)
  have ht := integral_mono (integrable_finset_sum _ hi) (h1.add h2)
    (section_count hP hh hr hN hm)
  simp only [Pi.add_apply] at ht
  rw [integral_finset_sum _ hi,integral_add h1 h2,integral_const_mul,integral_const_mul,hsi,
    integral_indicator_one (hP.image continuous_fst).measurableSet] at ht
  exact le_trans (le_of_eq (sum_congr rfl (fun i _ => (integral_indicator_one (hq i).measurableSet).symm))) ht

def flip (P : Set Point) : Set Point := Prod.swap ⁻¹' P

theorem flip_image (P : Set Point) : Prod.fst '' flip P = Prod.snd '' P := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩;exact ⟨q.swap,hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩;exact ⟨q.swap,hq,rfl⟩

theorem count_flip (hm : localCount U ρ N) : localCount (fun i => flip (U i)) ρ N := by
  intro A hA
  have hb : fits ρ (Prod.swap '' A) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [Prod.dist_eq,Prod.fst_swap,Prod.snd_swap,max_comm] using hA x hx y hy
  refine le_trans (le_of_eq ?_) (hm _ hb)
  apply sum_congr rfl
  intro i _
  have he : (A ∩ flip (U i)).Nonempty ↔ ((Prod.swap '' A) ∩ U i).Nonempty := by
    constructor
    · rintro ⟨q,hq,hu⟩;exact ⟨q.swap,⟨q,hq,rfl⟩,hu⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,hu⟩;exact ⟨q,hq,hu⟩
  simp [he]

theorem width_split (hP : IsCompact P) (hh : Convex ℝ P)
    (hU : ∀ i, IsClosed (U i)) (hr : 0 < ρ) (hN : 0 ≤ N) (hm : localCount U ρ N) :
    (∑ i, width (P ∩ U i)) ≤
      N*width P + (2*(Fintype.card ι:ℝ)/ρ) * volume.real P := by
  have ha := count_projection hP hh hU hr hN hm
  have hp : IsCompact (flip P) := by
    have he : flip P = Prod.swap '' P := by
      ext x;constructor
      · intro hx;exact ⟨x.swap,hx,rfl⟩
      · rintro ⟨q,hq,rfl⟩;exact hq
    rw [he]; exact hP.image continuous_swap
  have hv : Convex ℝ (flip P) := fun _ hx _ hy _ _ h₁ h₂ h₃ => hh hx hy h₁ h₂ h₃
  have hq := count_projection hp hv (fun i => (hU i).preimage continuous_swap)
    hr hN (count_flip hm)
  have hi (i : ι) : flip P ∩ Prod.swap ⁻¹' U i = flip (P ∩ U i) := rfl
  have hf : volume.real (flip P) = volume.real P :=
    Measure.measurePreserving_swap.measureReal_preimage hP.measurableSet.nullMeasurableSet
  simp_rw [hi,flip_image,hf] at hq
  unfold width
  rw [sum_add_distrib]
  exact (add_le_add ha hq).trans_eq (by ring)

end MAIS.CoinLine.Parity.PolySize
