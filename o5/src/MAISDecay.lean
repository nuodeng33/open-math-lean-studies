module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic

@[expose] public section

/-!
# Finite-group certificates for the MAIS A5 decay threshold

The half-size product lemma formalizes the last group-theoretic step in
the necessity direction of the equality argument for O52.
-/

open scoped Pointwise

namespace MAIS.Decay

section HalfSets

variable {G : Type*} [Group G]

private theorem ncard_left_translate (g : G) (A : Set G) :
    (g • A).ncard = A.ncard :=
  Set.ncard_image_of_injective A (mul_right_injective g)

private theorem ncard_right_translate (g : G) (A : Set G) :
    ((fun x => x * g) '' A).ncard = A.ncard :=
  Set.ncard_image_of_injective A (mul_left_injective g)

variable [Finite G]

/-- If three half-size sets satisfy `A * B ⊆ D`, the first two sets are
cosets of a common normal subgroup of index two and `D = A * B`. -/
theorem half_sets_cosets {A B D : Set G}
    (hA : 2 * A.ncard = Nat.card G) (hB : 2 * B.ncard = Nat.card G)
    (hD : 2 * D.ncard = Nat.card G) (hAB : A * B ⊆ D) :
    ∃ H : Subgroup G, H.index = 2 ∧ H.Normal ∧
      ∃ a₀ ∈ A, ∃ b₀ ∈ B,
        A = a₀ • (H : Set G) ∧ B = (fun x => x * b₀) '' (H : Set G) ∧ D = A * B := by
  have hG : 0 < Nat.card G := Nat.card_pos
  have hApos : 0 < A.ncard := by omega
  have hBpos : 0 < B.ncard := by omega
  obtain ⟨a₀, ha₀⟩ := (Set.ncard_pos (s := A)).mp hApos
  obtain ⟨b₀, hb₀⟩ := (Set.ncard_pos (s := B)).mp hBpos
  have h_translate_subset {a : G} (ha : a ∈ A) : a • B ⊆ A * B := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.mp hx
    exact Set.mul_mem_mul ha hb
  have h_translate {a : G} (ha : a ∈ A) : a • B = D := by
    refine Set.eq_of_subset_of_ncard_le ((h_translate_subset ha).trans hAB) ?_
    rw [ncard_left_translate]
    omega
  let H : Subgroup G := MulAction.stabilizer G B
  have hA_subset : A ⊆ a₀ • (H : Set G) := by
    intro a ha
    refine Set.mem_smul_set.mpr ⟨a₀⁻¹ * a, ?_, ?_⟩
    · apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul, h_translate ha, ← h_translate ha₀, inv_smul_smul]
    · simp [smul_eq_mul]
  have hB_subset : (fun x => x * b₀) '' (H : Set G) ⊆ B := by
    rintro _ ⟨g, hg, rfl⟩
    have hg' : g • B = B := MulAction.mem_stabilizer_iff.mp hg
    rw [← hg']
    exact Set.mem_smul_set.mpr ⟨b₀, hb₀, rfl⟩
  have hA_le_H : A.ncard ≤ (H : Set G).ncard := by
    simpa only [ncard_left_translate] using Set.ncard_le_ncard hA_subset
  have hH_le_B : (H : Set G).ncard ≤ B.ncard := by
    simpa only [ncard_right_translate] using Set.ncard_le_ncard hB_subset
  have hHcard : 2 * (H : Set G).ncard = Nat.card G := by omega
  have hHpos : 0 < (H : Set G).ncard := hApos.trans_le hA_le_H
  have h_index : H.index = 2 := by
    apply Nat.eq_of_mul_eq_mul_right hHpos
    have hc : Nat.card ↥H = (H : Set G).ncard := rfl
    simpa only [hc, hHcard] using H.index_mul_card
  have h_normal : H.Normal := ⟨fun x hx g => by
    simp_rw [Subgroup.mul_mem_iff_of_index_two h_index, hx, iff_true, inv_mem_iff]⟩
  refine ⟨H, h_index, h_normal, a₀, ha₀, b₀, hb₀, ?_, ?_, ?_⟩
  · apply Set.eq_of_subset_of_ncard_le hA_subset
    rw [ncard_left_translate]
    omega
  · symm
    apply Set.eq_of_subset_of_ncard_le hB_subset
    rw [ncard_right_translate]
    omega
  · exact subset_antisymm ((h_translate ha₀) ▸ h_translate_subset ha₀) hAB

end HalfSets

#print axioms half_sets_cosets


open scoped BigOperators

section Correlation

variable {G : Type*} [Group G] [Fintype G]

noncomputable section

def mean (f : G → ℝ) : ℝ := (∑ x, f x) / Fintype.card G

def center (f : G → ℝ) (x : G) : ℝ := f x - mean f

def sqNorm (f : G → ℝ) : ℝ := ∑ x, (f x) ^ 2

def parameterSqNorm (u v w : G → ℝ) : ℝ := sqNorm u + sqNorm v + sqNorm w

def correlation (u v w : G → ℝ) : ℝ :=
  (∑ a, ∑ b, center w (a * b) * max 0 (u a + v b)) / (Fintype.card G : ℝ) ^ 2

def universalBound (G : Type*) [Fintype G] : ℝ := 1 / (4 * Real.sqrt 2 * Fintype.card G)

private theorem card_pos_real : (0 : ℝ) < Fintype.card G :=
  Nat.cast_pos.mpr Fintype.card_pos

private theorem sum_left_translate (f : G → ℝ) (a : G) :
    (∑ b, f (a * b)) = ∑ b, f b :=
  Equiv.sum_comp (Equiv.mulLeft a) f

private theorem sum_right_translate (f : G → ℝ) (b : G) :
    (∑ a, f (a * b)) = ∑ a, f a :=
  Equiv.sum_comp (Equiv.mulRight b) f

private theorem sign_sum_zero (χ : G → ℝ) (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    (hneg : ∃ a, χ a = -1) : (∑ a, χ a) = 0 := by
  obtain ⟨a, ha⟩ := hneg
  have heq := sum_left_translate χ a
  simp only [hmul, ha, neg_one_mul, Finset.sum_neg_distrib] at heq
  linarith

omit [Group G] in
private theorem sign_sqnorm (χ : G → ℝ) (hχ : ∀ a, χ a = 1 ∨ χ a = -1) (c : ℝ) :
    sqNorm (fun a => c * χ a) = (Fintype.card G : ℝ) * c ^ 2 := by
  unfold sqNorm
  calc
    (∑ a, (c * χ a) ^ 2) = ∑ _a : G, c ^ 2 :=
      Finset.sum_congr rfl (fun a _ => by rcases hχ a with h | h <;> rw [h] <;> ring)
    _ = _ := by simp

/-- The actual full-table ReLU correlation and norm of the sign-character
neuron. The correlation uses centered output weights. -/
theorem sign_character_values (χ : G → ℝ)
    (hχ : ∀ a, χ a = 1 ∨ χ a = -1) (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    (hneg : ∃ a, χ a = -1) :
    correlation χ χ (fun x => Real.sqrt 2 * χ x) = Real.sqrt 2 / 2 ∧
      parameterSqNorm χ χ (fun x => Real.sqrt 2 * χ x) = 4 * Fintype.card G := by
  let c := Real.sqrt 2
  let g : ℝ := Fintype.card G
  have hsum := sign_sum_zero χ hmul hneg
  have hmean : mean (fun a => c * χ a) = 0 := by
    unfold mean
    rw [← Finset.mul_sum, hsum, mul_zero, zero_div]
  have hcen (a : G) : center (fun x => c * χ x) a = c * χ a := by simp [center, hmean]
  have hgate (a b : G) :
      c * χ (a * b) * max 0 (χ a + χ b) =
        c / 2 * (χ a + 1) * (χ b + 1) := by
    rw [hmul]
    rcases hχ a with ha | ha <;> rcases hχ b with hb | hb <;>
      rw [ha, hb] <;> norm_num
  have hplus : (∑ a, (χ a + 1)) = g := by
    simp [Finset.sum_add_distrib, hsum, g]
  have hrow (a : G) : (∑ b, c / 2 * (χ a + 1) * (χ b + 1)) = c / 2 * (χ a + 1) * g := by
    rw [← Finset.mul_sum, hplus]
  have htable : (∑ a, c / 2 * (χ a + 1) * g) = c / 2 * g ^ 2 := by
    calc
      _ = ∑ a, (c / 2 * g) * (χ a + 1) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [← Finset.mul_sum, hplus]; ring
  constructor
  · change (∑ a, ∑ b, center (fun x => c * χ x) (a * b) * max 0 (χ a + χ b)) /
        g ^ 2 = c / 2
    simp only [hcen, hgate, hrow, htable]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (card_pos_real (G := G)).ne')
  · have hu : sqNorm χ = g := by simpa [g] using sign_sqnorm χ hχ 1
    have hw : sqNorm (fun a => c * χ a) = g * 2 := by
      simpa [g, c, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] using sign_sqnorm χ hχ c
    unfold parameterSqNorm
    rw [hu, hw]
    change g + g + g * 2 = 4 * g
    ring

/-- An index-two subgroup gives a sign character attaining the constant in
the universal decay bound. -/
theorem index_two_sign_witness (H : Subgroup G) (hH : H.index = 2) :
    ∃ u v w : G → ℝ, 0 < parameterSqNorm u v w ∧
      correlation u v w = universalBound G * parameterSqNorm u v w := by
  classical
  let χ : G → ℝ := fun a => if a ∈ H then 1 else -1
  have hχ (a : G) : χ a = 1 ∨ χ a = -1 := by
    by_cases ha : a ∈ H <;> simp [χ, ha]
  have hmul (a b : G) : χ (a * b) = χ a * χ b := by
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
      simp [χ, Subgroup.mul_mem_iff_of_index_two hH, ha, hb]
  obtain ⟨a, ha⟩ := (Subgroup.index_eq_two_iff (H := H)).mp hH
  have hnot : a ∉ H := by
    have h := ha 1
    rw [xor_iff_iff_not, one_mul, iff_not_comm] at h
    exact h.mp H.one_mem
  have hneg : ∃ a, χ a = -1 := ⟨a, by simp [χ, hnot]⟩
  obtain ⟨hc, hn⟩ := sign_character_values χ hχ hmul hneg
  have hg := card_pos_real (G := G)
  refine ⟨χ, χ, fun x => Real.sqrt 2 * χ x, ?_, ?_⟩
  · rw [hn]
    positivity
  · rw [hc, hn, universalBound]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp [hg.ne']
    nlinarith

private theorem mean_mul_card_eq_sum (f : G → ℝ) :
    mean f * (Fintype.card G : ℝ) = ∑ a, f a := by
  exact div_mul_cancel₀ _ (card_pos_real (G := G)).ne'

private theorem center_sum (f : G → ℝ) : (∑ a, center f a) = 0 := by
  unfold center
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mean_mul_card_eq_sum, sub_self]

private theorem center_sqnorm_le (f : G → ℝ) : sqNorm (center f) ≤ sqNorm f := by
  have hcard := card_pos_real (G := G)
  have hsum := mean_mul_card_eq_sum f
  have h (a : G) : (center f a) ^ 2 =
      (f a) ^ 2 - (2 * mean f) * f a + (mean f) ^ 2 := by unfold center; ring
  unfold sqNorm
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hsum]
  nlinarith [mul_nonneg hcard.le (sq_nonneg (mean f))]

omit [Group G] in
private theorem sqNorm_nonneg (f : G → ℝ) : 0 ≤ sqNorm f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem relu_eq_add_abs (x : ℝ) : max 0 x = (x + |x|) / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, abs_of_nonneg hx]
    ring
  · rw [max_eq_left hx, abs_of_nonpos hx]
    ring

omit [Group G] in
private theorem table_sum_bound (z : G → G → G)
    (hrow : ∀ (f : G → ℝ) a, (∑ b, f (z a b)) = ∑ b, f b)
    (hcol : ∀ (f : G → ℝ) b, (∑ a, f (z a b)) = ∑ a, f a)
    (u v W : G → ℝ) (m : ℝ) (hW : (∑ a, W a) = 0) :
    (∑ a, ∑ b, W (z a b) * max 0 (u a + v b)) ≤
      (Fintype.card G : ℝ) * (Real.sqrt (sqNorm W) * Real.sqrt (sqNorm (fun b => v b - m))) / 2 := by
  have hRow (a : G) : (∑ b, W (z a b)) = 0 := by rw [hrow, hW]
  have hCol (b : G) : (∑ a, W (z a b)) = 0 := by rw [hcol, hW]
  have hu (a : G) : (∑ b, W (z a b) * u a) = 0 := by
    rw [← Finset.sum_mul, hRow, zero_mul]
  have hv : (∑ a, ∑ b, W (z a b) * v b) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [← Finset.sum_mul, hCol, zero_mul]
  have hbase (a : G) : (∑ b, W (z a b) * |u a + m|) = 0 := by
    rw [← Finset.sum_mul, hRow, zero_mul]
  have hshift (a b : G) :
      W (z a b) * max 0 (u a + v b) =
        (W (z a b) * u a + W (z a b) * v b + W (z a b) * |u a + m| +
          W (z a b) * (|u a + v b| - |u a + m|)) / 2 := by
    rw [relu_eq_add_abs]
    ring
  have hp (a b : G) :
      W (z a b) * (|u a + v b| - |u a + m|) ≤ |W (z a b)| * |v b - m| := by
    calc
      _ ≤ |W (z a b) * (|u a + v b| - |u a + m|)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        convert abs_abs_sub_abs_le_abs_sub (u a + v b) (u a + m) using 1
        congr 1
        ring
  have hcauchy (a : G) :
      (∑ b, |W (z a b)| * |v b - m|) ≤
        Real.sqrt (sqNorm W) * Real.sqrt (sqNorm (fun b => v b - m)) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun b => |W (z a b)|) (fun b => |v b - m|)
    simpa only [sq_abs, hrow (fun b => (W b) ^ 2) a, sqNorm] using h
  have hterms : (∑ a, ∑ b, W (z a b) * max 0 (u a + v b)) =
      (∑ a, ∑ b, W (z a b) * (|u a + v b| - |u a + m|)) / 2 := by
    simp only [hshift, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hu, hbase,
      zero_add, add_zero, hv]
  rw [hterms]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ ≤ ∑ a, (Real.sqrt (sqNorm W) * Real.sqrt (sqNorm (fun b => v b - m))) :=
      Finset.sum_le_sum (fun a _ => (Finset.sum_le_sum (fun b _ => hp a b)).trans (hcauchy a))
    _ = _ := by simp

private theorem uncentered_table_bound (z : G → G → G)
    (hrow : ∀ (f : G → ℝ) a, (∑ b, f (z a b)) = ∑ b, f b)
    (hcol : ∀ (f : G → ℝ) b, (∑ a, f (z a b)) = ∑ a, f a)
    (u v w : G → ℝ) :
    (∑ a, ∑ b, center w (z a b) * max 0 (u a + v b)) / (Fintype.card G : ℝ) ^ 2 ≤
      (Real.sqrt (sqNorm w) * Real.sqrt (sqNorm v)) / (2 * Fintype.card G) := by
  have hcard := card_pos_real (G := G)
  have hprod : Real.sqrt (sqNorm (center w)) * Real.sqrt (sqNorm (center v)) ≤
      Real.sqrt (sqNorm w) * Real.sqrt (sqNorm v) :=
    mul_le_mul (Real.sqrt_le_sqrt (center_sqnorm_le w))
      (Real.sqrt_le_sqrt (center_sqnorm_le v)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h := table_sum_bound z hrow hcol u v (center w) (mean v) (center_sum w)
  change _ ≤ (Fintype.card G : ℝ) * (Real.sqrt (sqNorm (center w)) *
    Real.sqrt (sqNorm (center v))) / 2 at h
  have h' := h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hcard.le)
    (by norm_num))
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2)
    (by positivity : (0 : ℝ) < 2 * Fintype.card G)).2
  have hh := mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ 2 * Fintype.card G by positivity)
  convert hh using 1
  ring

private theorem two_norm_bound (x y z g : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hg : 0 < g)
    (hxy : x ≤ y) :
    (Real.sqrt z * Real.sqrt x) / (2 * g) ≤ (x + y + z) / (4 * Real.sqrt 2 * g) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hx' := Real.sq_sqrt hx
  have hz' := Real.sq_sqrt hz
  have hsq := sq_nonneg (Real.sqrt 2 * Real.sqrt x - Real.sqrt z)
  have hh : 2 * Real.sqrt 2 * (Real.sqrt z * Real.sqrt x) ≤ x + y + z := by
    rw [sub_sq, mul_pow, hs, hx', hz'] at hsq
    nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  convert mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 2 * g by positivity) using 1; ring

/-- The universal sharp-constant bound for the actual single-neuron
correlation, with no sign or regularity assumptions on the weights. -/
theorem correlation_le_universal (u v w : G → ℝ) :
    correlation u v w ≤ universalBound G * parameterSqNorm u v w := by
  have hv := uncentered_table_bound (fun (a b : G) => a * b)
    sum_left_translate sum_right_translate u v w
  have hu := uncentered_table_bound (fun (a b : G) => b * a)
    sum_right_translate sum_left_translate v u w
  have hswap : (∑ a, ∑ b, center w (b * a) * max 0 (v a + u b)) =
      ∑ a, ∑ b, center w (a * b) * max 0 (u a + v b) := by
    rw [Finset.sum_comm]
    simp_rw [add_comm (v _) (u _)]
  rw [hswap] at hu
  change correlation u v w ≤ _ at hu hv
  have hg := card_pos_real (G := G)
  unfold universalBound parameterSqNorm
  rw [one_div_mul_eq_div]
  rcases le_total (sqNorm u) (sqNorm v) with h | h
  · exact hu.trans (two_norm_bound _ _ _ _ (sqNorm_nonneg u) (sqNorm_nonneg w) hg h)
  · simpa only [add_comm (sqNorm v) (sqNorm u)] using
      hv.trans (two_norm_bound _ _ _ _ (sqNorm_nonneg v) (sqNorm_nonneg w) hg h)

variable {ι : Type*} [Fintype ι]

def networkCorrelation (u v w : ι → G → ℝ) : ℝ := ∑ i, correlation (u i) (v i) (w i)

def networkSqNorm (u v w : ι → G → ℝ) : ℝ := ∑ i, parameterSqNorm (u i) (v i) (w i)

/-- Summed ReLU logits for the group multiplication task. -/
def networkLogits (u v w : ι → G → ℝ) (a b c : G) : ℝ :=
  ∑ i, w i c * max 0 (u i a + v i b)

theorem network_correlation_eq_centered_logits (u v w : ι → G → ℝ) :
    networkCorrelation u v w =
      (∑ a, ∑ b, center (networkLogits u v w a b) (a * b)) / (Fintype.card G : ℝ) ^ 2 := by
  have h (a b c : G) : center (networkLogits u v w a b) c =
      ∑ i, center (w i) c * max 0 (u i a + v i b) := by
    unfold center mean networkLogits
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    ring
  simp only [networkCorrelation, correlation, h, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

private theorem embed_one_neuron (j : ι) (u v w : G → ℝ) :
    ∃ u' v' w' : ι → G → ℝ, networkCorrelation u' v' w' = correlation u v w ∧
      networkSqNorm u' v' w' = parameterSqNorm u v w := by
  classical
  let u' (i : ι) := if i = j then u else 0
  let v' (i : ι) := if i = j then v else 0
  let w' (i : ι) := if i = j then w else 0
  have hC (i : ι) : correlation (u' i) (v' i) (w' i) = if i = j then correlation u v w else 0 := by
    by_cases hi : i = j <;> simp [u', v', w', hi, correlation, center, mean]
  have hN (i : ι) :
      parameterSqNorm (u' i) (v' i) (w' i) = if i = j then parameterSqNorm u v w else 0 := by
    by_cases hi : i = j <;> simp [u', v', w', hi, parameterSqNorm, sqNorm]
  exact ⟨u', v', w', by simp [networkCorrelation, hC], by simp [networkSqNorm, hN]⟩

/-- A real constant bounds the variational ratio at any positive finite
width exactly when it bounds the single-neuron ratio. -/
theorem network_bound_iff [Nonempty ι] (L : ℝ) :
    (∀ u v w : ι → G → ℝ, networkCorrelation u v w ≤ L * networkSqNorm u v w) ↔
      ∀ u v w : G → ℝ, correlation u v w ≤ L * parameterSqNorm u v w := by
  constructor
  · intro h u v w
    obtain ⟨j⟩ := ‹Nonempty ι›
    obtain ⟨u', v', w', hc, hn⟩ := embed_one_neuron j u v w
    simpa only [hc, hn] using h u' v' w'
  · intro h u v w
    unfold networkCorrelation networkSqNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => h (u j) (v j) (w j))

/-- The universal bound holds at arbitrary finite width. -/
theorem network_correlation_le_universal (u v w : ι → G → ℝ) :
    networkCorrelation u v w ≤ universalBound G * networkSqNorm u v w := by
  unfold networkCorrelation networkSqNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => correlation_le_universal (u j) (v j) (w j))

/-- At any positive finite width an index-two subgroup attains the
universal bound on a network of positive squared norm. -/
theorem network_index_two_sign_witness [Nonempty ι] (H : Subgroup G) (hH : H.index = 2) :
    ∃ u v w : ι → G → ℝ, 0 < networkSqNorm u v w ∧
      networkCorrelation u v w = universalBound G * networkSqNorm u v w := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨u, v, w, hp, he⟩ := index_two_sign_witness H hH
  obtain ⟨u', v', w', hc, hn⟩ := embed_one_neuron j u v w
  exact ⟨u', v', w', hn.symm ▸ hp, by rw [hc, hn, he]⟩

/-- The exact maximum of the full-table correlation-to-norm ratio at any
positive finite width on a group with an index-two subgroup. -/
theorem index_two_ratio_isGreatest [Nonempty ι] (H : Subgroup G) (hH : H.index = 2) :
    IsGreatest {L : ℝ | ∃ u v w : ι → G → ℝ, 0 < networkSqNorm u v w ∧
      L = networkCorrelation u v w / networkSqNorm u v w} (universalBound G) := by
  constructor
  · obtain ⟨u, v, w, hp, he⟩ := network_index_two_sign_witness (ι := ι) H hH
    exact ⟨u, v, w, hp, (eq_div_iff (ne_of_gt hp)).mpr he.symm⟩
  · rintro _ ⟨u, v, w, hp, rfl⟩
    exact (div_le_iff₀ hp).mpr (network_correlation_le_universal u v w)

end

end Correlation

#print axioms sign_character_values
#print axioms index_two_sign_witness
#print axioms correlation_le_universal
#print axioms network_bound_iff
#print axioms network_correlation_eq_centered_logits
#print axioms network_correlation_le_universal
#print axioms network_index_two_sign_witness
#print axioms index_two_ratio_isGreatest

end MAIS.Decay
