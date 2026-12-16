import ParitySameSignLatch

noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Mixed Filter Finset Real
open scoped Topology
attribute [local irreducible] live
set_option maxHeartbeats 900000

def plusPhase (j n : ℕ) := j+2*n
theorem plusPhase_step (j n : ℕ) : plusPhase j (n+1) = plusPhase j n+2 := by
  unfold plusPhase; omega
theorem plusPhase_tendsto (j : ℕ) : Tendsto (plusPhase j) atTop atTop := by
  exact tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by change n ≤ j+2*n; omega) tendsto_id

theorem to_late_shift {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) (s : ℕ) :
    ∀ᶠ n in atTop, p (n+s) :=
  ((tendsto_add_atTop_iff_nat s).mpr (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)).eventually h

theorem choose_positive_phase {Y : ℕ → State} {t : Site}
    (ha0 : ∀ n, a (Y n) ≠ 0) (hAlt : Alternates Y) :
    ∃ j, ∀ n, 0 < signedRead t (Y (plusPhase j n)) ∧
      signedRead t (Y (plusPhase j n+1)) < 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (oriented_alternates ha0 hAlt t)
  have hj : ∃ j ≥ N, 0 < signedRead t (Y j) := by
    by_cases h : 0 < signedRead t (Y N)
    · exact ⟨N,le_rfl,h⟩
    · exact ⟨N+1,by omega,(hN _ le_rfl).mpr h⟩
  obtain ⟨j,hj,hj'⟩ := hj
  have hp (n : ℕ) : 0 < signedRead t (Y (plusPhase j n)) := by
    induction n with
    | zero => simpa [plusPhase] using hj'
    | succ n ih =>
      rw [plusPhase_step]
      exact (hN _ (by unfold plusPhase; omega)).mpr
        (fun h => ((hN _ (by unfold plusPhase; omega)).mp h) ih)
  refine ⟨j,fun n => ⟨hp n,?_⟩⟩
  exact lt_of_le_of_ne (le_of_not_gt (fun h =>
    ((hN _ (by unfold plusPhase; omega)).mp h) (hp n))) (signedRead_ne t (ha0 _))

theorem gate_coeff_bounds {Y : ℕ → State} {U : Hidden} {t : Site}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    {ζ A B : ℝ}
    (hc₀ : 0 < orientedSlope ζ t (orientedMask U t ζ false))
    (hc₁ : 0 < orientedSlope ζ t (orientedMask U t ζ true))
    (hsep : orientedSlope ζ t (orientedMask U t ζ false) <
      A*orientedSlope ζ t (orientedMask U t ζ true)) (hB : B < 1) :
    ∀ᶠ n in atTop,
      0 < orientedActual ζ t (orientedMask U t ζ false) (Y n) ∧
      0 < orientedActual ζ t (orientedMask U t ζ true) (Y n) ∧
      orientedActual ζ t (orientedMask U t ζ false) (Y n) <
        A*orientedActual ζ t (orientedMask U t ζ true) (Y (n+1)) ∧
      B*orientedActual ζ t (orientedMask U t ζ true) (Y (n+1)) <
        orientedActual ζ t (orientedMask U t ζ true) (Y n) := by
  let c₀ := orientedSlope ζ t (orientedMask U t ζ false)
  let c₁ := orientedSlope ζ t (orientedMask U t ζ true)
  have h₀ := orientedActual_limit ha hu ζ t (orientedMask U t ζ false)
  have h₁ := orientedActual_limit ha hu ζ t (orientedMask U t ζ true)
  have h₁' := h₁.comp ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop))
  have hsep' : 0 < A*c₁-c₀ := sub_pos.mpr hsep
  have hB' : 0 < c₁-B*c₁ := by
    have hh := mul_lt_mul_of_pos_right hB hc₁
    linarith only [hh]
  filter_upwards [h₀.eventually (lt_mem_nhds hc₀),h₁.eventually (lt_mem_nhds hc₁),
    ((h₁'.const_mul A).sub h₀).eventually (lt_mem_nhds hsep'),
    (h₁.sub (h₁'.const_mul B)).eventually (lt_mem_nhds hB')] with n hn hm hp hq
  exact ⟨hn,hm,sub_pos.mp hp,sub_pos.mp hq⟩

theorem physical_entry_and_keep {η ζ A B : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site}
    (he : 0 < η) (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hAlt : Alternates Y)
    (ht : g U t=0) (huniq : ∀ i, i ≠ t → g U i ≠ 0)
    (hclean : ∀ n, g (u (Y n)) t ≠ 0) (hζ : ζ=1 ∨ ζ = -1)
    (hc₀ : 0 < orientedSlope ζ t (orientedMask U t ζ false))
    (hc₁ : 0 < orientedSlope ζ t (orientedMask U t ζ true))
    (hsep : orientedSlope ζ t (orientedMask U t ζ false) <
      A*orientedSlope ζ t (orientedMask U t ζ true)) (hB : B < 1) :
    ∀ᶠ n in atTop, 0 < signedRead t (Y n) →
      (orientGate ζ t (Y n) < orientGate ζ t (Y (n+1))) ∧
      (orientGate ζ t (Y (n+2)) < orientGate ζ t (Y (n+1))) ∧
      (¬ 0 < orientGate ζ t (Y n) → 0 < orientGate ζ t (Y (n+2)) → rate Y n < A) ∧
      (0 < orientGate ζ t (Y n) → rate Y n ≤ B → 0 < orientGate ζ t (Y (n+2))) := by
  let z (n : ℕ) := orientGate ζ t (Y n)
  let C (b : Bool) (n : ℕ) := orientedActual ζ t (orientedMask U t ζ b) (Y n)
  have hm := orient_mask_tail hu ht huniq hclean hζ
  have hg := gate_coeff_bounds ha hu hc₀ hc₁ hsep hB
  filter_upwards [hm,to_late_shift hm 1,hg,to_late_shift hg 1,oriented_alternates ha0 hAlt t]
    with n hm0 hm1 hg0 hg1 hA hp
  have hn : signedRead t (Y (n+1)) < 0 :=
    lt_of_le_of_ne (le_of_not_gt (fun h => (hA.mp h) hp)) (signedRead_ne t (ha0 _))
  have V₀ := oriented_actual_step η ζ t (Y n)
  have V₁ := oriented_actual_step η ζ t (Y (n+1))
  rw [←hy n,hm0] at V₀
  rw [←hy (n+1),hm1] at V₁
  change z (n+1)-z n = η*signedRead t (Y n)*C (decide (0<z n)) n at V₀
  change z (n+2)-z (n+1) = η*signedRead t (Y (n+1))*C (decide (0<z (n+1))) (n+1) at V₁
  have hpp (k : ℕ) : 0 < amplitude Y k := abs_pos.mpr (ha0 k)
  have P₀ : signedRead t (Y n) = amplitude Y n := by
    rw [amplitude,←abs_signedRead t (Y n),abs_of_pos hp]
  have P₁ : signedRead t (Y (n+1)) = -amplitude Y (n+1) := by
    rw [amplitude,←abs_signedRead t (Y (n+1)),abs_of_neg hn,neg_neg]
  rw [P₀] at V₀
  rw [P₁] at V₁
  change (0<C false n) ∧ (0<C true n) ∧ _ ∧ _ at hg0
  change (0<C false (n+1)) ∧ (0<C true (n+1)) ∧ _ ∧ _ at hg1
  have hPos (k : ℕ) (h₀ : 0<C false k) (h₁ : 0<C true k) :
      0 < C (decide (0 < z k)) k := by
    by_cases h : 0<z k <;> simp [h,h₀,h₁]
  have hz₀ : z n < z (n+1) := by
    linarith only [V₀,mul_pos (mul_pos he (hpp n)) (hPos _ hg0.1 hg0.2.1)]
  have hz₁ : z (n+2) < z (n+1) := by
    linarith only [V₁,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (neg_neg_of_pos (hpp (n+1))))
      (hPos _ hg1.1 hg1.2.1)]
  refine ⟨hz₀,hz₁,fun h₀ h₂ => ?_,fun h₀ hr => ?_⟩
  · have h₁ := h₂.trans hz₁
    rw [decide_eq_false h₀] at V₀
    rw [decide_eq_true h₁] at V₁
    have hi := entry_ratio (le_of_not_gt h₀) h₂ (mul_pos he (hpp n)) hg1.2.1
      V₀ (show z (n+2)-z (n+1) = -(η*amplitude Y (n+1))*C true (n+1) by rw [V₁];ring)
      hg0.2.2.1.le
    unfold rate
    convert hi using 1
    field_simp [he.ne',(hpp n).ne']
  · have h₁ := h₀.trans hz₀
    rw [decide_eq_true h₀] at V₀
    rw [decide_eq_true h₁] at V₁
    have hR := (div_le_iff₀ (hpp n)).mp hr
    have hGrow := mul_lt_mul_of_pos_right hg0.2.2.2 (mul_pos he (hpp n))
    have hBound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR he.le) hg1.2.1.le
    nlinarith only [h₀,V₀,V₁,hGrow,hBound]

#print axioms choose_positive_phase
#print axioms physical_entry_and_keep
end MAIS.CoinLine.Parity.SingleTail

