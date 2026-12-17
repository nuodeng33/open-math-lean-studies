module

public import KBorderMark

@[expose] public section

/-! Nonexistence for the actual distant-node extension: a negative mark
closes the first even-order counterexample; any obstruction propagates. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PositiveUnity (c : ι → ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ oneSpectrum (diagonal d*physicalK c)

theorem physical_scaled_distantK (c d : ι → ℝ) (e t : ℝ) (ht : t ≠ 0)
    (h : ∀ i, 1-t*c i ≠ 0) :
    diagonal (distantWeights d e)*physicalK (distantNodes c t) = scaledKBorder c d (t*e) t := by
  rw [physical_distantBlock c ht h,scaledKBorder]
  have H := scaled_distantBlock (physicalK c) c d 1 t (t*e) ht
  rw [mul_comm t, mul_div_cancel_right₀ _ ht] at H
  rwa [mul_comm e t] at H

theorem K_border_bad_sequence (c : ι → ℝ)
    (h : ∃ᶠ t : ℝ in 𝓝[>] 0, PositiveUnity (distantNodes c t)) :
    ∃ (t : ℕ → ℝ) (d : ℕ → ι → ℝ) (b : ℕ → ℝ),
      Tendsto t atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, 0 < t k) ∧ (∀ k i, 0 ≤ d k i) ∧
      (∀ k, 0 ≤ b k) ∧
      ∀ᶠ k in atTop, 0 < b k ∧ oneSpectrum (scaledKBorder c (d k) (b k) (t k)) := by
  obtain ⟨t,ht,hs⟩ := exists_seq_forall_of_frequently h
  choose p hp hW using hs
  let d (k : ℕ) (i : ι) := p k (.inl i)
  let e (k : ℕ) := p k (.inr ())
  let b (k : ℕ) := max (t k) 0 * e k
  have ht₀ := ht.mono_right nhdsWithin_le_nhds
  have htt := ht.eventually (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x)
  refine ⟨t,d,b,ht₀,htt,(fun k i => (hp k (.inl i)).le),
    (fun k => mul_nonneg (le_max_right _ _) (hp k (.inr ())).le),?_⟩
  filter_upwards [htt,ht₀.eventually (eventually_distant_guards c)] with k htk hg
  have hEq : p k = distantWeights (d k) (e k) := by funext i; cases i <;> rfl
  have hWk := hW k
  rw [hEq,physical_scaled_distantK c _ _ _ htk.ne' hg] at hWk
  exact ⟨by simpa [b,max_eq_left htk.le] using mul_pos htk (hp k (.inr ())),
    by simpa [b,max_eq_left htk.le] using hWk⟩

theorem distant_obstruction_of_obstruction (c : ι → ℝ)
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor (physicalK c) s ≠ 0)
    (hno : ¬ PositiveUnity c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ PositiveUnity (distantNodes c t) := by
  by_contra H
  have H' : ∃ᶠ t : ℝ in 𝓝[>] 0, PositiveUnity (distantNodes c t) :=
    (Filter.not_eventually.mp H).mono (fun _ h => not_not.mp h)
  obtain ⟨t,d,b,ht,_,hd,hb,hs⟩ := K_border_bad_sequence c H'
  obtain ⟨_,_,w,hwp,hwc,_,_⟩ := K_border_seq_cluster c hm t d b ht hd hb
    (hs.mono fun _ h => h.2)
  exact hno ⟨w,hwp,hwc⟩

theorem distant_obstruction_of_negative_mark [Nonempty ι] (c d₀ : ι → ℝ)
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor (physicalK c) s ≠ 0)
    (hev : Even (Fintype.card ι+1))
    (hd₀ : oneSpectrum (diagonal d₀*physicalK c))
    (huniq : ∀ d : ι → ℝ, (∀ i, 0<d i) →
      oneSpectrum (diagonal d*physicalK c) → d = d₀)
    (hneg : (∑ i, (((diagonal d₀*physicalK c-1)^(Fintype.card ι-1))*ᵥd₀) i) < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ PositiveUnity (distantNodes c t) := by
  by_contra H
  have H' : ∃ᶠ t : ℝ in 𝓝[>] 0, PositiveUnity (distantNodes c t) :=
    (Filter.not_eventually.mp H).mono (fun _ h => not_not.mp h)
  obtain ⟨t,d,b,ht,htp,hd,hb,hs⟩ := K_border_bad_sequence c H'
  obtain ⟨φ,hφ,w,hwp,hwc,hdl,hbl⟩ := K_border_seq_cluster c hm t d b ht hd hb
    (hs.mono fun _ h => h.2)
  rw [huniq w hwp hwc] at hdl
  have H := (K_border_mark_limit c d₀ hd₀ (ht.comp hφ.tendsto_atTop) hdl hbl).eventually
    (eventually_lt_nhds hneg)
  obtain ⟨k,hk,⟨hbp,hSp⟩,hSign⟩ := ((hφ.tendsto_atTop.eventually htp).and
    ((hφ.tendsto_atTop.eventually hs).and H)).exists
  have hEq := K_border_exact_last_det c (d (φ k)) (b (φ k)) (t (φ k)) hSp
  have hp := hev.pow_nonneg (borderLast c (b (φ k)) (t (φ k)))
  rw [hEq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (mul_pos hk hbp) hSign)

#print axioms IE28.distant_obstruction_of_obstruction
#print axioms IE28.distant_obstruction_of_negative_mark

end
end IE28
