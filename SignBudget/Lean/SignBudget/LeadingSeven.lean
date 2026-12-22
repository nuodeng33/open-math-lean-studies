module

public import SignBudget.TopSeven

@[expose] public section

/-!
# Reduction of the sharp leading lower bound to an algebraic inequality

The only optimization assumption in the last implication is on the
three-parameter obstruction surface. The passage from the original
infimum to the surface uses near-minimizers along shrinking intervals.
-/

set_option autoImplicit false
open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Four

theorem seven_surface (h ε : ℕ → ℝ) (P : ℕ → Poly) (u : ℝ)
    (hh : ∀ n, 0 < h n) (h1 : ∀ n, h n < 1)
    (hz : Tendsto h atTop (𝓝 0)) (hp : ∀ n, Feasible 4 (P n))
    (he : ∀ n, Fits (P n) (1-h n) (ε n))
    (hl : Tendsto (fun n => ε n / (h n)^7) atTop (𝓝 u)) :
    ∃ a b c : ℝ, obstructionAt (C a * Z + remainder7 b c) = 0 ∧
      |b|+|c| ≤ 131072*u/429 := by
  obtain ⟨b,c,φ,_,hcut,hbound⟩ := seven_limit h ε P u hh h1 hz hp he hl
  let V (n : ℕ) := C (2048/429)*P (φ n)
  have hv (n : ℕ) : Feasible 4 (V n) := by
    obtain ⟨S,hS,hm⟩ := hp (φ n)
    exact ⟨_,hS,scale _ hm⟩
  obtain ⟨a,ha⟩ := top7_limit V hv hcut
  exact ⟨a,b,c,ha,hbound (top7_bounded V hv hcut)⟩

theorem leading_seven_surface (u : ℝ)
    (hu : Tendsto (fun h : ℝ => E 4 (1-h)/h^7) (𝓝[>] 0) (𝓝 u)) :
    ∃ a b c : ℝ, obstructionAt (C a * Z + remainder7 b c) = 0 ∧
      |b|+|c| ≤ 131072*u/429 := by
  let h (n : ℕ) := 1 / ((n:ℝ)+1+1)
  have hh (n : ℕ) : 0 < h n := by unfold h; positivity
  have h1 (n : ℕ) : h n < 1 := by
    unfold h
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : Tendsto h atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,h] using
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hs : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hh⟩
  have hx (n : ℕ) : ∃ ε, ∃ P, Feasible 4 P ∧ Fits P (1-h n) ε ∧
      ε < E 4 (1-h n) + (h n)^8 := by
    obtain ⟨ε,⟨P,hP,hf⟩,he⟩ := exists_lt_of_csInf_lt (errors_nonempty 4 (1-h n))
      (lt_add_of_pos_right (E 4 (1-h n)) (pow_pos (hh n) 8))
    exact ⟨ε,P,hP,hf,he⟩
  choose ε P hp hf he using hx
  refine seven_surface h ε P u hh h1 hz hp hf ?_
  have hl : Tendsto (fun n => E 4 (1-h n) / (h n)^7) atTop (𝓝 u) := hu.comp hs
  have hr := hl.add hz
  rw [add_zero] at hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
  · intro n
    exact div_le_div_of_nonneg_right (E_le (hp n) (hf n)) (pow_pos (hh n) 7).le
  · intro n
    have h' := div_le_div_of_nonneg_right (he n).le (pow_pos (hh n) 7).le
    rw [add_div,show (h n)^8 / (h n)^7 = h n by
      rw [pow_succ',mul_div_cancel_right₀ _ (pow_pos (hh n) 7).ne']] at h'
    exact h'

theorem leading_seven_lower (β : ℝ)
    (hB : ∀ a b c : ℝ, obstructionAt (C a * Z + remainder7 b c) = 0 → β ≤ |b|+|c|)
    (u : ℝ) (hu : Tendsto (fun h : ℝ => E 4 (1-h)/h^7) (𝓝[>] 0) (𝓝 u)) :
    429*β/131072 ≤ u := by
  obtain ⟨a,b,c,ha,hbc⟩ := leading_seven_surface u hu
  linarith [hB a b c ha]

end SignBudget.Four
