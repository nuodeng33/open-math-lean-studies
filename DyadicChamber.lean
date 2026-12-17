module

public import NormalizedChamber
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open Matrix Filter Set Topology

namespace IE28
noncomputable section

private def approxDyadic {n : ℕ} (c : NormalizedChamber n) (m : ℕ) (i : Fin (n+1)) : ℝ :=
  if i = Fin.last n then 1 else (⌊c.val i * (2:ℝ)^m⌋ : ℤ) / (2:ℝ)^m

private theorem approx_error {n : ℕ} (c : NormalizedChamber n) (m : ℕ) (i : Fin (n+1)) :
    |approxDyadic c m i - c.val i| ≤ ((2:ℝ)^m)⁻¹ := by
  unfold approxDyadic
  split
  · subst i
    rw [c.property.2.2, sub_self, abs_zero]
    positivity
  · let y : ℝ := (2:ℝ)^m
    have hy : 0 < y := by positivity
    change |((⌊c.val i*y⌋ : ℤ) : ℝ)/y-c.val i| ≤ y⁻¹
    rw [show ((⌊c.val i*y⌋ : ℤ) : ℝ)/y-c.val i =
      (((⌊c.val i*y⌋ : ℤ) : ℝ)-c.val i*y)/y from by
        rw [sub_div, mul_div_cancel_right₀ _ hy.ne']]
    rw [abs_div, abs_of_pos hy, inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ hy.le
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (c.val i*y)],
      by linarith [Int.floor_le (c.val i*y)]⟩

private theorem approx_tendsto {n : ℕ} (c : NormalizedChamber n) :
    Tendsto (approxDyadic c) atTop (𝓝 c.val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => by
    rw [Real.dist_eq]
    exact approx_error c m i)
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))

/-- Dyadic tuples with a common denominator are dense in the exact
relative strictly increasing positive chamber with last coordinate one. -/
theorem exists_dyadic_in_open_chamber {n : ℕ} (c₀ : NormalizedChamber n)
    {O : Set (NormalizedChamber n)} (ho : IsOpen O) (hc₀ : c₀ ∈ O) :
    ∃ c ∈ O, ∃ m : ℕ, ∀ i, ∃ a : ℤ, c.val i = (a : ℝ) / (2:ℝ)^m := by
  obtain ⟨V,hV,hVO⟩ := isOpen_induced_iff.mp ho
  have h0 : c₀.val ∈ V := by
    change c₀ ∈ Subtype.val ⁻¹' V
    rw [hVO]
    exact hc₀
  have hT := approx_tendsto c₀
  have hi (i : Fin (n+1)) : Tendsto (fun m => approxDyadic c₀ m i) atTop (𝓝 (c₀.val i)) :=
    tendsto_pi_nhds.mp hT i
  have hp : ∀ᶠ m in atTop, ∀ i, 0 < approxDyadic c₀ m i :=
    Filter.eventually_all.mpr (fun i => (hi i).eventually (lt_mem_nhds (c₀.property.2.1 i)))
  have hm : ∀ᶠ m in atTop, StrictMono (approxDyadic c₀ m) := by
    exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => by
      by_cases hij : i < j
      · exact ((hi i).eventually_lt (hi j) (c₀.property.1 hij)).mono (fun _ hm _ => hm)
      · exact Eventually.of_forall (fun _ hh => (hij hh).elim)))
  obtain ⟨m,hV',hpos,hmono⟩ := ((hT.eventually (hV.mem_nhds h0)).and (hp.and hm)).exists
  let c : NormalizedChamber n :=
    ⟨approxDyadic c₀ m, hmono, hpos, by simp [approxDyadic]⟩
  have ho' : c ∈ O := by
    rw [← hVO]
    exact hV'
  refine ⟨c,ho',m,fun i => ?_⟩
  change ∃ a : ℤ, approxDyadic c₀ m i = (a : ℝ)/(2:ℝ)^m
  unfold approxDyadic
  split
  · refine ⟨(2:ℤ)^m, ?_⟩
    push_cast
    exact (div_self (by positivity : (2:ℝ)^m ≠ 0)).symm
  · exact ⟨_,rfl⟩

theorem normalized_chamber_stiff_gap_dyadic {n : ℕ} (c₀ : NormalizedChamber n)
    (hminors : ∀ s : Set (Fin (n+1)), s.Nonempty → principalMinor (physicalK c₀.val) s ≠ 0)
    (hno : ∀ d : Fin (n+1) → ℝ, (∀ i, 0 < d i) →
      ¬ RepeatedOne (diagonal d * physicalK c₀.val)) :
    ∃ O : Set (NormalizedChamber n), IsOpen O ∧ c₀ ∈ O ∧
      (∃ c ∈ O, ∃ m : ℕ, ∀ i, ∃ a : ℤ, c.val i = (a : ℝ) / (2:ℝ)^m) ∧
      ∃ ε > 0, ∀ c ∈ O, ∀ d : Fin (n+1) → ℝ, (∀ i, 0 < d i) →
        ε ≤ rootRadius ((1 : Matrix _ _ ℂ) - cm ((diagonal d)⁻¹ * collocationQ c.val)) := by
  obtain ⟨O,hO,hc,hgap⟩ := normalized_chamber_stiff_gap c₀ hminors hno
  exact ⟨O,hO,hc,exists_dyadic_in_open_chamber c₀ hO hc,hgap⟩

#print axioms IE28.exists_dyadic_in_open_chamber
#print axioms IE28.normalized_chamber_stiff_gap_dyadic

end
end IE28
