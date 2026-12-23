module

public import SignCompetition.Routes
public import SignCompetition.Gaps

/-!
A nonzero margin at each affordable setup. The prepared interval lies
on one side of the target. A free rescaling of the final readout uses
both sides. This will permit an actual robust program at the stated
precision, including the smallest certified gap.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget SignBudget.Concrete

namespace SignCompetition.Routes

theorem accuracy_range (k : ℕ) : accuracy k ∈ Ioo (0 : ℝ) 1 := by
  unfold accuracy
  exact ⟨by positivity, (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 25/54)
    (pow_le_one₀ (by norm_num) (by norm_num : (1:ℝ)/10 ≤ 1))).trans_lt (by norm_num)⟩

theorem rescale_strict {M : ℕ} {p : Poly} {a ε : ℝ} (hp : Feasible M p)
    (he : ε ∈ Ioo (0 : ℝ) 1) (hm : Moves p a (1-ε)) : E M a < ε := by
  let s := 1 + ε/2
  let η := ε*(1+ε)/2
  have h₀ := he.1
  have h₁ := he.2
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 + η := by unfold s η; nlinarith
  have hl : s*(1-ε) = 1-η := by unfold s η; ring
  have hlt : η < ε := by unfold η; nlinarith
  have hb (u : ℝ) (hu : u ∈ Icc (1-ε) 1) :
      1-η ≤ s*u ∧ s*u ≤ 1+η :=
    ⟨hl ▸ mul_le_mul_of_nonneg_left hu.1 hs.le, (mul_le_of_le_one_right hs.le hu.2).trans hs'⟩
  obtain ⟨S, hS, h⟩ := hp
  apply lt_of_le_of_lt (E_le (show Feasible M (C s * p) from ⟨S, hS, scale _ h⟩) ?_) hlt
  refine ⟨by unfold η; positivity, ?_⟩
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := hm x hx
  have hp₁ := hb _ hx₁
  have hp₂ := hb _ hx₂
  simp only [eval_mul, eval_C, abs_le]
  constructor <;> constructor <;> linarith

private theorem setup_margin {m M k : ℕ} {a : ℝ}
    (hp : ∃ P, Feasible m P ∧ Moves P a start) (hm : m + 8*k ≤ M) :
    E M a < accuracy k := by
  obtain ⟨P, hP, h⟩ := hp
  obtain ⟨Q, hQ, hq⟩ := Asymmetric.explicit_iterate k
    (by norm_num [start] : start ≤ 1) (by norm_num [start])
  have he : Asymmetric.tailError k start = accuracy k := by
    unfold Asymmetric.tailError accuracy
    rw [show 54/25*(1-start) = 1/10 by norm_num [start]]
  rw [he] at hq
  exact rescale_strict ((hP.comp hQ).mono hm) (accuracy_range k) (h.comp hq)

theorem certified_margin {M k : ℕ} {δ : ℝ} (h : Certified M k δ) :
    0 < δ ∧ E M δ < accuracy k := by
  rcases h with ⟨n, hn, hg⟩ | ⟨L, hL, hg⟩ | ⟨L, hL, hg⟩
  · have hd : 0 < δ := lt_of_lt_of_le (by unfold directGap; positivity)
      (directGap_le_iff.mpr hg)
    exact ⟨hd, setup_margin (prepare n hd.le hg) hn⟩
  · exact ⟨lt_of_lt_of_le (by positivity) hg, setup_margin (prepare_cheb L hg) hL⟩
  · exact ⟨lt_of_lt_of_le (by positivity) hg, setup_margin (prepare_lag L hg) hL⟩

theorem first_gap {M k : ℕ} (hm : 6+8*k ≤ M) :
    ∃ a ∈ Ioo (0 : ℝ) 1, (∀ δ, Certified M k δ ↔ a ≤ δ) ∧ E M a < accuracy k := by
  obtain ⟨a, _, hc, _⟩ := least_threshold ((thresholds_nonempty_iff M k).mpr hm)
  have h := certified_margin ((hc a).mpr le_rfl)
  have hu : a ≤ 5/32 := (hc _).mp (Or.inl ⟨0, hm, by norm_num⟩)
  exact ⟨a, ⟨h.1, hu.trans_lt (by norm_num)⟩, hc, h.2⟩

theorem certified_best {M n L : ℕ} {δ : ℝ}
    (hd : ((2:ℝ)^L)⁻¹ ≤ δ) (hn : 5/32 ≤ (5/2)^n*δ) (hm : bestCost n L ≤ M) :
    Certified M ((M - bestCost n L)/8) δ := by
  have h : bestCost n L + 8*((M-bestCost n L)/8) ≤ M := by omega
  rcases min_choice (directCost n) (min (chebCost L) (lagCost L)) with he | he
  · exact Or.inl ⟨n, by unfold bestCost at *; omega, hn⟩
  · rcases min_choice (chebCost L) (lagCost L) with hc | hc
    · exact Or.inr (Or.inl ⟨L, by unfold bestCost at *; omega, hd⟩)
    · exact Or.inr (Or.inr ⟨L, by unfold bestCost at *; omega, hd⟩)

/-- The complete varying-precision rule. The graph is fixed before δ,
and its weights only need the tail index k. -/
theorem indexed_program (M : ℕ) :
    ∃ z : ℕ → Params M, ∀ (n L : ℕ) (δ : ℝ),
      ((2:ℝ)^L)⁻¹ ≤ δ → 5/32 ≤ (5/2)^n*δ → bestCost n L ≤ M →
      let k := (M-bestCost n L)/8
      Fits (program M (z k)) δ (accuracy k) := by
  choose z hz using fixed_program M
  exact ⟨z, fun _ _ _ hd hn hm => hz _ _ (certified_best hd hn hm)⟩

end SignCompetition.Routes
