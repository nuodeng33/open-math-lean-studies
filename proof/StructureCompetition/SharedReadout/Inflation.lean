module

public import StructureCompetition.SharedReadout.Quantiles

/-!
# Covering a cell without continuity of the exact cost

Strengthening the approximation in SHARED-READOUT.md §2. Charge
extra mass where a continuous minorant is inaccurate. If there
is no good center near the midpoint, the cell must be short.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set MeasureTheory Filter Topology
noncomputable section

def inflated (f g : ℝ → ℝ) (δ θ t : ℝ) : ℝ :=
  g t + (θ^2 * δ)⁻¹ * (f t - g t)

def cellFactor (θ : ℝ) := (1+2*θ)*(1+θ)

variable {f g : ℝ → ℝ} {δ θ x y : ℝ}

lemma cellFactor_ge (h : 0 < θ) : 1 ≤ cellFactor θ := by
  unfold cellFactor
  nlinarith

lemma inflated_ge (hfg : ∀ t, g t ≤ f t) (hδ : 0 < δ) (t : ℝ) :
    g t ≤ inflated f g δ θ t :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (hfg t)))

lemma inflated_integrable (hf : locallyIntegrableWeight f) (hg : Continuous g) :
    locallyIntegrableWeight (inflated f g δ θ) :=
  fun u v => (hg.intervalIntegrable u v).add
    (((hf u v).sub (hg.intervalIntegrable u v)).const_mul _)

lemma inflated_mass (hf : locallyIntegrableWeight f) (hg : Continuous g) (δ θ : ℝ) :
    mass (inflated f g δ θ) π = mass g π + (θ^2 * δ)⁻¹ * (mass f π - mass g π) := by
  have hi := hf 0 π
  have hj := hg.intervalIntegrable (μ := volume) 0 π
  simp only [mass,inflated]
  rw [intervalIntegral.integral_add hj ((hi.sub hj).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi hj]

private lemma middle_estimate {l r : ℝ} (hl : x ≤ l) (hlr : l ≤ r) (hr : r ≤ y)
    (hδ : 0 < δ) (hθ : 0 < θ) (hfg : ∀ t, g t ≤ f t) (hg : ∀ t, δ ≤ g t)
    (hbad : ∀ t ∈ Icc l r, g t + θ*δ < f t)
    (hi : locallyIntegrableWeight (inflated f g δ θ)) :
    (1/θ) * (r-l) ≤ mass (inflated f g δ θ) y - mass (inflated f g δ θ) x := by
  have hm := (mass_strict hi hδ fun t => (hg t).trans (inflated_ge hfg hδ t)).monotone
  refine (integral_constant_lower hlr hi ?_).trans (sub_le_sub (hm hr) (hm hl))
  intro t ht
  have hp : θ*δ ≤ f t - g t := by linarith [hbad t ht]
  calc
    (1:ℝ) / θ = (θ^2 * δ)⁻¹ * (θ*δ) := by field_simp
    _ ≤ (θ^2 * δ)⁻¹ * (f t - g t) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := le_add_of_nonneg_left (hδ.le.trans (hg t))

theorem cell_center (hδ : 0 < δ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hfg : ∀ t, g t ≤ f t) (hg : ∀ t, δ ≤ g t) (hf : ∀ t, f t ≤ 1)
    (hi : locallyIntegrableWeight (inflated f g δ θ)) (hxy : x ≤ y)
    (hvar : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, g u ≤ g v + θ*δ) :
    ∃ c ∈ Icc x y, ∀ t ∈ Icc x y,
      f c * |t-c| ≤ cellFactor θ * (mass (inflated f g δ θ) y - mass (inflated f g δ θ) x) / 2 := by
  let l := (x+y)/2 - θ*(y-x)/2
  let r := (x+y)/2 + θ*(y-x)/2
  have hm := mul_le_of_le_one_left (sub_nonneg.mpr hxy) hθ'
  have hl : x ≤ l := by unfold l; linarith
  have hr : r ≤ y := by unfold r; linarith
  have hmid : l ≤ r := by
    unfold l r
    linarith [mul_nonneg hθ.le (sub_nonneg.mpr hxy)]
  have hp (u : ℝ) : 0 ≤ f u := hδ.le.trans ((hg u).trans (hfg u))
  by_cases h : ∃ c ∈ Icc l r, f c ≤ g c + θ*δ
  · obtain ⟨c,hc,hgood⟩ := h
    have hc' := Icc_subset_Icc hl hr hc
    have hlow : f c / (1+2*θ) * (y-x) ≤
        mass (inflated f g δ θ) y - mass (inflated f g δ θ) x := by
      refine integral_constant_lower hxy hi ?_
      intro u hu
      refine le_trans ?_ (inflated_ge hfg hδ u)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hvar c hc' u hu,mul_le_mul_of_nonneg_left (hg u) hθ.le]
    refine ⟨c,hc',?_⟩
    intro t ht
    have hd : |t-c| ≤ (1+θ)*(y-x)/2 := by
      rw [abs_le]
      unfold l r at hc
      constructor <;> linarith [ht.1,ht.2,hc.1,hc.2]
    calc
      _ ≤ f c * ((1+θ)*(y-x)/2) := mul_le_mul_of_nonneg_left hd (hp c)
      _ = cellFactor θ * (f c / (1+2*θ) * (y-x)) / 2 := by
        unfold cellFactor
        have hh : 0 < 1+2*θ := by positivity
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlow (zero_le_one.trans (cellFactor_ge hθ))) (by norm_num)
  · push Not at h
    have hs := middle_estimate hl hmid hr hδ hθ hfg hg h hi
    rw [show (1:ℝ)/θ*(r-l) = y-x by unfold r l; field_simp; ring] at hs
    refine ⟨(x+y)/2,⟨by linarith,by linarith⟩,?_⟩
    intro t ht
    have ht' : |t-(x+y)/2| ≤ (y-x)/2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (ht'.trans
      (div_le_div_of_nonneg_right (hs.trans (le_mul_of_one_le_left
        ((sub_nonneg.mpr hxy).trans hs) (cellFactor_ge hθ))) (by norm_num)))

end
end StructureCompetition.SharedReadout
