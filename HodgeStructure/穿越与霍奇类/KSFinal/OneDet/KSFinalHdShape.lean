import KSFinalHdGrowth

namespace KSFinal
namespace OneDet

open PowerSeries RamifiedJet

variable {K : Type*} [Field K] {d : ℕ}

theorem map_read (n : ℕ) (h : ℕ → K⟦X⟧) (q : Fin (d+1) → K⟦X⟧) (i : ℕ) :
    jet K n (read h q i) = read (jet K n ∘ h) (jet K n ∘ q) i := by
  simp [read]

theorem monic_rep (n : ℕ) (q : Fin (d+1) → Jet K n) (hq : q (Fin.last d) = 1) :
    ∃ v : Fin (d+1) → K⟦X⟧, v (Fin.last d) = 1 ∧ jet K n ∘ v = q := by
  choose f hf using fun i => Ideal.Quotient.mk_surjective (q i)
  refine ⟨Function.update f (Fin.last d) 1, by simp, ?_⟩
  funext i
  by_cases hi : i = Fin.last d
  · simp [hi, hq]
  · simpa only [Function.comp_apply, Function.update_of_ne hi, jet] using hf i

theorem fits_jet (n d : ℕ) (h : ℕ → K⟦X⟧) :
    Fits (jet K n ∘ h) d 0 ↔ Fits h d (X ^ (n+1)) := by
  have hj (u : K⟦X⟧) : jet K n u = 0 ↔ X ^ (n+1) ∣ u := by
    rw [jet, Ideal.Quotient.eq_zero_iff_mem, cut, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q,hq,hr⟩
    obtain ⟨v,hv,e⟩ := monic_rep n q hq
    refine ⟨v,hv,fun i => (hj _).mp ?_⟩
    rw [map_read, e]
    exact zero_dvd_iff.mp (hr i)
  · rintro ⟨v,hv,hr⟩
    refine ⟨jet K n ∘ v, by simp [hv], fun i => zero_dvd_iff.mpr ?_⟩
    rw [← map_read]
    exact (hj _).mpr (hr i)

variable [Algebra ℚ K]

theorem jet_recurrence (D : Derivation ℚ K K) (x : K⟦X⟧) (d n : ℕ) :
    Fits (jet K n ∘ taylor D x) d 0 ↔
      leading (taylor D x) d * X ^ (n+1) ∣ leading (taylor D x) (d+1) := by
  rw [fits_jet]
  exact fit_test (vertical D) (vertical_preserves D) _ (tower_rule D x) d _

theorem recurrence_budget (D : Derivation ℚ K K) (x : K⟦X⟧) (d : ℕ) :
    ∃ b : K⟦X⟧, leading (taylor D x) (d+1) = leading (taylor D x) d * b ∧
      ∀ n : ℕ, Fits (jet K n ∘ taylor D x) d 0 ↔ (↑(n+1) : ℕ∞) ≤ b.order := by
  obtain ⟨b,hb,he⟩ := exact_order_step (vertical D) (vertical_preserves D) _
    (tower_rule D x) d
  refine ⟨b,hb,fun n => ?_⟩
  rw [fits_jet, he, X_pow_dvd_iff, PowerSeries.nat_le_order_iff]

theorem valuation_convex (D : Derivation ℚ K K) (x : K⟦X⟧) (d : ℕ) :
    (leading (taylor D x) (d+1)).order + (leading (taylor D x) (d+1)).order ≤
      (leading (taylor D x) d).order + (leading (taylor D x) (d+2)).order := by
  obtain ⟨c,hc⟩ := convex (vertical D) (vertical_preserves D) _ (tower_rule D x) d
  have he := congrArg PowerSeries.order hc
  simp only [pow_two, order_mul] at he
  rw [he]
  exact le_self_add

end OneDet
end KSFinal
