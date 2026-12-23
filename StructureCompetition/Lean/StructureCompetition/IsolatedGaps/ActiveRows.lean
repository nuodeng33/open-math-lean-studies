module

public import StructureCompetition.IsolatedGaps.Axes

/-! Uniform row estimates on normalized misses and their exact unscaled versions. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {l : Level} {Y : ℝ[X]} {z g β c : ℝ} {i : ℕ}

lemma clear_off (hi : i ∉ baseRows) (p : ℝ[X]) : (clearEarly p).coeff i = p.coeff i := by
  simp only [baseRows,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  simp only [clearEarly,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
    ite_eq_right hi.1,ite_eq_right hi.2.1,ite_eq_right hi.2.2.1,ite_eq_right hi.2.2.2,
    mul_zero,add_zero,sub_zero]

lemma active_low (hi : i < l.degree-3) (he : i ∉ baseRows) (Y : ℝ[X]) (z : ℝ) :
    (active l Y z).coeff i = Y.coeff i := by
  rw [active,clear_off he,tail,coeff_sub]
  simp only [header,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_right (by omega : i ≠ l.degree),
    ite_eq_right (by omega : i ≠ l.degree-2),ite_eq_right (by omega : i ≠ l.degree-3),
    mul_zero,add_zero,sub_zero]

theorem normalized_active (l : Level) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℝ[X]) (z g c : ℝ), Head l Y z 1 g → Miss l c Y →
      ∀ i, ActiveRow l i → |Y.coeff i| ≤ K := by
  obtain ⟨C,hc,h⟩ := bounded_miss l
  refine ⟨4+Real.sqrt C,by positivity,?_⟩
  rintro Y z g c hy hm i ⟨hi,he⟩
  have hh := l.degree_pos
  have hp := Real.sqrt_nonneg C
  rcases (show i = l.degree-1 ∨ i = l.degree-2 ∨ i = l.degree-3 ∨ i < l.degree-3 by omega)
    with rfl|rfl|rfl|hl
  · rw [hy.center,abs_zero];linarith
  · obtain ⟨h₁,h₂,_⟩ := miss_bounds hy hm
    rw [hy.2.1,abs_of_pos (by linarith : 0 < z)]
    linarith
  · rw [hy.2.2.1,abs_one];linarith
  have hu := (normSq_row l (active l Y z) hl).trans (h Y z g c hy hm).le
  rw [active_low hl he] at hu
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hu).trans (by linarith)

theorem raw_active (l : Level) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℝ[X]) (z β g c : ℝ), Head l Y z β g → ¬ Full l c Y →
      ∀ i, ActiveRow l i → |Y.coeff i| ≤ K * |root3 β| ^ (l.degree-i) := by
  obtain ⟨K,hk,h⟩ := normalized_active l
  refine ⟨K,hk,?_⟩
  intro Y z β g c hy hm i hi
  obtain ⟨hb,he⟩ := normalized_miss hy hm
  have hn := hi.1
  have hu (p : ℝ[X]) : (dilate l.degree (root3 β) p).coeff i =
      p.coeff i / root3 β ^ (l.degree-i) := by
    have hv := dilate_row l.degree (root3_ne hb) p (Nat.sub_le l.degree i)
    rwa [Nat.sub_sub_self hn.le] at hv
  have hh := h _ _ _ _ (normalize_head hy hb) he i hi
  rw [hu,abs_div,abs_pow] at hh
  exact (div_le_iff₀ (pow_pos (abs_pos.mpr (root3_ne hb)) _)).mp hh

end

end StructureCompetition.IsolatedGaps
