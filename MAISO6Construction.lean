module

public import MAISO6Submersion

@[expose] public section

/-! Interior, fully active, genuinely mixed exact fits with p³-dimensional
image derivative. Width H is labelled by p² base slots and H−p² free slots. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6SquareProbes MAIS.O6Noncancelling Real Filter Topology
variable {p k : ℕ}

theorem normSq_continuous {J : Type} [Fintype J] :
    Continuous (normSq : Params J p → ℝ) := by
  unfold normSq
  fun_prop

variable [NeZero p]
theorem family_continuous (k : ℕ) (D : Output p) : Continuous (family k D) := by
  apply continuous_pi
  rintro (⟨i,j⟩|l)
  · simp only [family]
    fun_prop
  · have hs : Continuous (fun x : ℝ => spike x (0 : Fin p)) := by
      apply continuous_pi
      intro a
      by_cases ha : 0=a <;> simp [spike,ha] <;> fun_prop
    simp only [family]
    exact (hs.comp (continuous_id.mul continuous_const)).prodMk
      (hs.prodMk (continuous_pi fun _ => continuous_id))

theorem interior_positive (k : ℕ) (D : Output p) (hp : 3 ≤ p) (ho : Odd p) :
    ∃ t, 0 < t ∧ √(normSq (family k D t)) < radius p ∧
    ∀ j, 0 < ∑ c, (family k D t j).2.2 c := by
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), √(normSq (family k D t)) < radius p := by
    have hi₀ : √(normSq (family k D 0)) < radius p :=
      Real.sqrt_lt' (by unfold radius; positivity) |>.mpr
        ((norm_start k D).trans_lt (radius_slack hp ho))
    exact (((normSq_continuous.comp (family_continuous k D)).sqrt).continuousAt).eventually
      (gt_mem_nhds hi₀)
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, 0 < ∑ c, (family k D t (.inl (i,j))).2.2 c := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous (fun t => ∑ c, (family k D t (.inl (i,j))).2.2 c) := by
      simp only [family]; fun_prop
    have he : 0 < ∑ c, (family k D 0 (.inl (i,j))).2.2 c := by
      simp only [family,zero_pow (by decide : 3 ≠ 0),zero_mul,sub_zero,baseOutput_sum]
      positivity
    exact hc.continuousAt.eventually (lt_mem_nhds he)
  obtain ⟨t,⟨ht₁,ht₂⟩,ht⟩ := (((hi.and hb).filter_mono (nhdsWithin_le_nhds
    (s:=Set.Ioi (0:ℝ)))).and (eventually_mem_nhdsWithin)).exists
  refine ⟨t,ht,ht₁,?_⟩
  rintro (⟨i,j⟩|l)
  · exact ht₂ i j
  · exact Finset.sum_pos (fun _ _ => show (0:ℝ) < t from ht) Finset.univ_nonempty

theorem mixed_regular_fit {H : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hH : p^2 ≤ H) :
    ∃ w : Params (Slots p (H-p^2)) p, Fintype.card (Slots p (H-p^2)) = H ∧
      output w = target ∧ √(normSq w) < radius p ∧
      (∀ j, active w j ∧ ¬singleFrequency w j) ∧ distinctRays w ∧ noncancelling w ∧
      Function.Surjective (fderiv ℝ output w) := by
  let k := H-p^2
  obtain ⟨D,hD⟩ := positiveReadout_surjective η_pos.ne' (excess k : Output p)
  obtain ⟨t,ht,hi,hs⟩ := interior_positive k D (by omega) ho
  have tag := family_tagged k D ht
  have hn := tag.noncancel hs
  refine ⟨family k D t,?_,fit_family D hD t,hi,fun j =>
    ⟨active_of_noncancel hn j,tag.mixed (by omega) j⟩,tag.separate (by omega),hn,
      full_rank k D t⟩
  simp only [Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,← pow_two]
  omega

#print axioms mixed_regular_fit
end
end MAIS.O6
