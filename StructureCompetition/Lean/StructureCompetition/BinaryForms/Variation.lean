module

public import StructureCompetition.BinaryForms.Trial

/-! First and second variations on the spectral ball. One-sided tests suffice once the first variation vanishes. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d : ℕ} {P Q H : ℝ[X]}

theorem positive_limit_nonpos {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t≤0) : f 0≤0 :=
  le_of_tendsto hc.continuousWithinAt h

theorem vanishing_error {a b : ℝ} (h : ∀ ε : ℝ, 0<ε → a≤ε*b) : a≤0 := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), a-t*b≤0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_nonpos.mpr (h t ht)
  simpa only [zero_mul,sub_zero] using
    positive_limit_nonpos (f := fun t => a-t*b) (by fun_prop) he

theorem LocalMaximum.first_nonpos (hm : LocalMaximum d P) (hq : Form d Q)
    (h : ∀ s∈contacts d P, traceForm d Q s=0) : pair d P Q≤0 := by
  apply vanishing_error (b := energy d P)
  intro ε he
  have hb := hm.scaled hq (show Form d 0 by simp [Form]) (r := fun t => 1+ε*t)
    (by fun_prop) (by simp) (small_first_bound hm.2.1 h he)
  let f (t : ℝ) := 2*pair d P Q + t*energy d Q-(2*ε+t*ε^2)*energy d P
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), f t≤0 := by
    filter_upwards [hb,self_mem_nhdsWithin] with t ht hp
    rw [show trial P Q 0 t=P+t • Q by simp [trial],energy_step] at ht
    apply le_of_mul_le_mul_left _ (show 0<t from hp)
    unfold f
    linarith only [ht]
  have hh := positive_limit_nonpos (f := f) (by unfold f;fun_prop) hn
  unfold f at hh
  linarith only [hh]

theorem LocalMaximum.first (hm : LocalMaximum d P) (hq : Form d Q)
    (h : ∀ s∈contacts d P, traceForm d Q s=0) : pair d P Q=0 := by
  have hn := hm.first_nonpos (hq.scale (-1)) (by
    intro s hs
    rw [trace_scale,h s hs,mul_zero])
  rw [pair_scale_right] at hn
  linarith only [hn,hm.first_nonpos hq h]

theorem LocalMaximum.second (hm : LocalMaximum d P) (hq : Form d Q) (hh : Form d H)
    (hc : Compares d P Q H) (hz : pair d P Q=0) :
    energy d Q+2*pair d P H≤0 := by
  apply vanishing_error (b := 2*energy d P)
  intro ε he
  have hb := hm.scaled hq hh (r := fun t => 1+ε*t^2)
    (by fun_prop) (by simp) (hc.bound hm.1 hm.2.1 he)
  let f (t : ℝ) := energy d Q+2*pair d P H + 2*t*pair d Q H +
    t^2*energy d H-(2*ε+t^2*ε^2)*energy d P
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), f t≤0 := by
    filter_upwards [hb,self_mem_nhdsWithin] with t ht hp
    rw [trial_energy,hz] at ht
    apply le_of_mul_le_mul_left _ (pow_pos (show 0<t from hp) 2)
    unfold f
    linarith only [ht]
  have hh := positive_limit_nonpos (f := f) (by unfold f;fun_prop) hn
  unfold f at hh
  linarith only [hh]

theorem LocalMaximum.rotating (hm : LocalMaximum d P) (hq : Form d Q) (hh : Form d H)
    (hc : ∀ s∈contacts d P, RotationAt d P Q H s) : energy d Q+2*pair d P H≤0 := by
  refine hm.second hq hh (fun s hs => .inl (hc s hs)) (hm.first hq ?_)
  intro s hs
  obtain ⟨a,_,he,_⟩ := hc s hs
  rw [he.self_of_nhds,contact_stationary hm.1 hm.2.1 hs.2,mul_zero]

end
end StructureCompetition.BinaryForms
