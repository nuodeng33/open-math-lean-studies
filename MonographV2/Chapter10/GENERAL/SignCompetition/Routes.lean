module

public import SignCompetition.CircuitCore

/-!
For a fixed number of tail iterations, every affordable setup certifies
one closed upper ray of gaps. The finitely many rays have a smallest
endpoint whenever at least one setup is affordable. A program compiled
at that endpoint meets the same bound over the whole union.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set SignBudget SignBudget.Concrete

namespace SignCompetition.Routes

/-- Store the actual program after applying the common accuracy tail.
The coefficients are fixed at the input gap `a`. -/
private theorem compile_setup {m M k : ℕ} {a : ℝ}
    (hp : ∃ P, Feasible m P ∧ Moves P a start) (hm : m + 8*k ≤ M) :
    ∃ z : Params M, ∀ δ : ℝ, a ≤ δ → Fits (program M z) δ (accuracy k) := by
  obtain ⟨P, hP, h⟩ := hp
  obtain ⟨Q, hQ, hq⟩ := Asymmetric.explicit_iterate k
    (by norm_num [start] : start ≤ 1) (by norm_num [start])
  have he : Asymmetric.tailError k start = accuracy k := by
    unfold Asymmetric.tailError accuracy
    rw [show 54/25*(1-start) = 1/10 by norm_num [start]]
  rw [he] at hq
  obtain ⟨z, hz⟩ := compile ((hP.comp hQ).mono hm)
  refine ⟨z, fun δ hδ => ?_⟩
  have hu : 1 - accuracy k ≤ 1 := sub_le_self _ (by unfold accuracy; positivity)
  rw [hz]
  simpa only [sub_sub_cancel] using (((h.restrict hδ).comp hq).fits hu)

def directGap (n : ℕ) : ℝ := (5/32)/(5/2)^n

theorem directGap_le_iff {n : ℕ} {δ : ℝ} :
    directGap n ≤ δ ↔ 5/32 ≤ (5/2)^n * δ :=
  div_le_iff₀' (by positivity)

/-- Each budget implication is separate. Every witness compiles to the same
padded graph and works on its entire certified range of gaps. -/
theorem compile_routes (M k : ℕ) :
    (∀ n, directCost n + 8*k ≤ M → ∃ z : Params M, ∀ δ : ℝ,
      5/32 ≤ (5/2)^n * δ → Fits (program M z) δ (accuracy k)) ∧
    (∀ L, chebCost L + 8*k ≤ M → ∃ z : Params M, ∀ δ : ℝ,
      ((2:ℝ)^L)⁻¹ ≤ δ → Fits (program M z) δ (accuracy k)) ∧
    (∀ L, lagCost L + 8*k ≤ M → ∃ z : Params M, ∀ δ : ℝ,
      ((2:ℝ)^L)⁻¹ ≤ δ → Fits (program M z) δ (accuracy k)) := by
  refine ⟨fun n hn => ?_, fun L hL => compile_setup (prepare_cheb L le_rfl) hL,
    fun L hL => compile_setup (prepare_lag L le_rfl) hL⟩
  have hgap : 0 ≤ directGap n := by unfold directGap; positivity
  obtain ⟨z, hz⟩ := compile_setup (prepare n hgap (directGap_le_iff.mp le_rfl)) hn
  exact ⟨z, fun δ hδ => hz δ (directGap_le_iff.mpr hδ)⟩

/-- Exactly the disjunction of the three sufficient conditions. -/
def Certified (M k : ℕ) (δ : ℝ) : Prop :=
  (∃ n, directCost n + 8*k ≤ M ∧ 5/32 ≤ (5/2)^n * δ) ∨
  (∃ L, chebCost L + 8*k ≤ M ∧ ((2:ℝ)^L)⁻¹ ≤ δ) ∨
  (∃ L, lagCost L + 8*k ≤ M ∧ ((2:ℝ)^L)⁻¹ ≤ δ)

def thresholds (M k : ℕ) : Set ℝ :=
  (directGap '' {n | directCost n + 8*k ≤ M}) ∪
  ((fun L : ℕ => ((2:ℝ)^L)⁻¹) '' {L | chebCost L + 8*k ≤ M ∨ lagCost L + 8*k ≤ M})

theorem thresholds_finite (M k : ℕ) : (thresholds M k).Finite := by
  have hd : {n | directCost n + 8*k ≤ M} ⊆ Iic M := by
    intro n hn
    simp only [mem_ofPred_eq, directCost] at hn
    exact mem_Iic.mpr (by omega)
  have hc : {L | chebCost L + 8*k ≤ M ∨ lagCost L + 8*k ≤ M} ⊆ Iic M := by
    intro L hL
    simp only [mem_ofPred_eq, chebCost, lagCost] at hL
    exact mem_Iic.mpr (by omega)
  exact (((finite_Iic M).subset hd).image _).union (((finite_Iic M).subset hc).image _)

theorem certified_iff {M k : ℕ} {δ : ℝ} :
    Certified M k δ ↔ ∃ a ∈ thresholds M k, a ≤ δ := by
  constructor
  · rintro (⟨n, hn, h⟩ | ⟨L, hL, h⟩ | ⟨L, hL, h⟩)
    · exact ⟨_, Or.inl ⟨n, hn, rfl⟩, directGap_le_iff.mpr h⟩
    · exact ⟨_, Or.inr ⟨L, Or.inl hL, rfl⟩, h⟩
    · exact ⟨_, Or.inr ⟨L, Or.inr hL, rfl⟩, h⟩
  · rintro ⟨_, (⟨n, hn, rfl⟩ | ⟨L, hL, rfl⟩), h⟩
    · exact Or.inl ⟨n, hn, directGap_le_iff.mp h⟩
    · exact Or.inr (hL.imp (fun hc => ⟨L, hc, h⟩) (fun hg => ⟨L, hg, h⟩))

/-- Select the least affordable threshold before the requested gap is given. -/
theorem least_threshold {M k : ℕ} (hne : (thresholds M k).Nonempty) :
    ∃ a ∈ thresholds M k, (∀ δ : ℝ, Certified M k δ ↔ a ≤ δ) ∧
      ∃ z : Params M, ∀ δ : ℝ, a ≤ δ → Fits (program M z) δ (accuracy k) := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ id (thresholds_finite M k) hne
  refine ⟨a, ha, fun δ => ?_, ?_⟩
  · rw [certified_iff]
    exact ⟨fun ⟨b, hb, h⟩ => le_trans (hmin b hb) h, fun h => ⟨a, ha, h⟩⟩
  · obtain ⟨hd, hc, hg⟩ := compile_routes M k
    rcases ha with ⟨n, hn, rfl⟩ | ⟨L, hL, rfl⟩
    · obtain ⟨z, hz⟩ := hd n hn
      exact ⟨z, fun δ hδ => hz δ (directGap_le_iff.mp hδ)⟩
    · exact hL.elim (hc L) (hg L)

/-- One parameter vector works at the stated precision, with no slack,
even if the affordable route and its index depend on the gap. -/
theorem fixed_program (M k : ℕ) :
    ∃ z : Params M, ∀ δ : ℝ, Certified M k δ → Fits (program M z) δ (accuracy k) := by
  by_cases h : (thresholds M k).Nonempty
  · obtain ⟨_, _, ha, z, hz⟩ := least_threshold h
    exact ⟨z, fun δ hδ => hz δ ((ha δ).mp hδ)⟩
  · refine ⟨0, fun _ hδ => False.elim (h ?_)⟩
    obtain ⟨a, ha, _⟩ := certified_iff.mp hδ
    exact ⟨a, ha⟩

theorem bestCost_lower (n L : ℕ) : 6 ≤ bestCost n L := by
  simp only [bestCost, directCost, chebCost, lagCost]
  omega

theorem bestCost_eq_six_iff (n L : ℕ) : bestCost n L = 6 ↔ n = 0 := by
  simp only [bestCost, directCost, chebCost, lagCost]
  omega

theorem thresholds_nonempty_iff (M k : ℕ) :
    (thresholds M k).Nonempty ↔ 6 + 8*k ≤ M := by
  constructor
  · rintro ⟨_, (⟨n, hn, rfl⟩ | ⟨L, hL, rfl⟩)⟩
    · simp only [mem_ofPred_eq, directCost] at hn
      omega
    · simp only [mem_ofPred_eq, chebCost, lagCost] at hL
      omega
  · exact fun h => ⟨_, Or.inl ⟨0, h, rfl⟩⟩

/-- A dyadic input imposes a lower bound on the *direct formula*.
This makes the comparisons independent of which admissible n is used. -/
private theorem direct_dyadic {n L : ℕ}
    (hn : 5/32 ≤ (5/2:ℝ)^n * ((2:ℝ)^L)⁻¹) :
    4*L + 6 < 3 * directCost n := by
  have h : (2:ℝ)^L < (5/2:ℝ)^n * 2^3 := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hn
    linarith only [hn, pow_pos (by norm_num : (0:ℝ) < 2) L]
  have hp : (2:ℝ)^(2*L) < 2^(3*n+6) := by
    calc
      (2:ℝ)^(2*L) = ((2:ℝ)^L)^2 := by rw [mul_comm, pow_mul]
      _ < ((5/2:ℝ)^n * 2^3)^2 := by gcongr
      _ = ((5/2:ℝ)^2)^n * 2^6 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, ← pow_mul (2:ℝ)]
      _ ≤ ((2:ℝ)^3)^n * 2^6 := by gcongr; norm_num
      _ = (2:ℝ)^(3*n+6) := by rw [pow_add, pow_mul]
  have hi := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hp
  unfold directCost
  omega

private theorem clog_eq {x k : ℕ} (hl : 2^(k-1) < x) (hu : x ≤ 2^k) :
    Nat.clog 2 x = k := by
  have h₁ := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hl
  have h₂ := Nat.clog_le_of_le_pow hu
  omega

/-- The admissible direct indices in the comparisons below are nonempty. -/
theorem dyadic_admissible (L : ℕ) : 5/32 ≤ (5/2:ℝ)^L * ((2:ℝ)^L)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) (by norm_num : (5:ℝ)/32 ≤ 1)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

/-- At gap 1/2 the direct setup already uses its minimum possible budget. -/
theorem direct_wins :
    5/32 ≤ (5/2:ℝ)^0 * ((2:ℝ)^1)⁻¹ ∧
    directCost 0 < chebCost 1 ∧ directCost 0 < lagCost 1 := by
  refine ⟨by norm_num, ?_⟩
  simp only [directCost, chebCost, lagCost]
  omega

/-- At gap 2^(-512) the Chebyshev setup strictly wins. -/
theorem cheb_wins {n : ℕ} (hn : 5/32 ≤ (5/2:ℝ)^n * ((2:ℝ)^512)⁻¹) :
    chebCost 512 < directCost n ∧ chebCost 512 < lagCost 512 := by
  have h := direct_dyadic hn
  have hc : Nat.clog 2 (512-12) = 9 := clog_eq (by norm_num) (by norm_num)
  have hb : Nat.clog 2 (512+1) = 10 := clog_eq (by norm_num) (by norm_num)
  have hp : Nat.clog 2 (16*(4*10+18)^2) = 16 := clog_eq (by norm_num) (by norm_num)
  simp only [chebCost, lagCost, hc, hb, hp]
  omega

/-- At gap 2^(-(2^100)) the lagged setup strictly wins. -/
theorem lag_wins {n : ℕ} (hn : 5/32 ≤ (5/2:ℝ)^n * ((2:ℝ)^(2^100:ℕ))⁻¹) :
    lagCost (2^100) < directCost n ∧ lagCost (2^100) < chebCost (2^100) := by
  have h := direct_dyadic hn
  have hc : Nat.clog 2 (2^100-12) = 100 := clog_eq (by norm_num) (by norm_num)
  have hb : Nat.clog 2 (2^100+1) = 101 := clog_eq (by norm_num) (by norm_num)
  have hp : Nat.clog 2 (16*(4*101+18)^2) = 22 := clog_eq (by norm_num) (by norm_num)
  simp only [chebCost, lagCost, hc, hb, hp]
  omega

end SignCompetition.Routes
