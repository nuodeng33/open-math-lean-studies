import GramCombined

open scoped Classical
noncomputable section
namespace BoundaryGram

open Matrix Finset

variable {X Z : Type} [Fintype X] [Fintype Z]

private theorem scale_dot (u v : Z → ℝ) (b : ℕ) :
    ((2 : ℝ)^b • u) ⬝ᵥ ((2 : ℝ)^b • v) = (u ⬝ᵥ v) * (4 : ℝ)^b := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, mul_comm]

/-- At order j a common dyadic dilation contributes the mode 4^(j+1). -/
theorem scale_moment (z : X → Z → ℝ) (c : X → ℝ) (b j : ℕ) :
    moment (fun i => (2 : ℝ)^b • z i) c 0 j =
      moment z c 0 j * ((4 : ℝ)^(j+1))^b := by
  simp only [moment, reading_eq, zero_add, scale_dot, sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  rw [mul_pow, ← pow_mul (4 : ℝ), Nat.mul_comm b, pow_mul]
  simp only [mul_assoc]

/-- Dilation cannot increase the number of distinct nonzero Gram entries. -/
theorem scale_card (z : X → Z → ℝ) (b : ℕ) :
    (entries (fun i => (2 : ℝ)^b • z i)).card ≤ (entries z).card := by
  have hsub : entries (fun i => (2 : ℝ)^b • z i) ⊆
      (entries z).image (fun a => a * (4 : ℝ)^b) := by
    intro a ha
    obtain ⟨hne, hm⟩ := mem_erase.mp ha
    obtain ⟨⟨i,l⟩, _, rfl⟩ := mem_image.mp hm
    change ((2 : ℝ)^b • z i) ⬝ᵥ ((2 : ℝ)^b • z l) ≠ 0 at hne
    rw [scale_dot] at hne
    refine mem_image.mpr ⟨z i ⬝ᵥ z l, ?_, (scale_dot _ _ _).symm⟩
    exact mem_erase.mpr ⟨left_ne_zero_of_mul hne, mem_image.mpr ⟨(i,l), mem_univ _, rfl⟩⟩
  exact (card_le_card hsub).trans card_image_le

/-- A discrepant boundary moment is detected by one of n dyadic dilations. -/
theorem scaled_score (z y : X → Z → ℝ) (c : X → ℝ)
    {n : ℕ} {R : ℝ} (hR : R ≠ 0)
    (he : ∃ j < n, moment z c 0 j ≠ moment y c 0 j) :
    ∃ b : ℕ, b < n ∧ score (fun i => (2 : ℝ)^b • z i) c R n ≠
      score (fun i => (2 : ℝ)^b • y i) c R n := by
  let f : ℕ → ℝ := fun j => (4 : ℝ)^(j+1)
  have hf : Function.Injective f := by
    intro i j hij
    have h := (pow_right_strictMono₀ (show (1 : ℝ) < 4 by norm_num)).injective hij
    exact Nat.add_right_cancel h
  let S := (range n).image f
  have h0 : (0 : ℝ) ∉ S := by
    intro hz
    obtain ⟨i, _, hi⟩ := mem_image.mp hz
    exact (pow_ne_zero (i+1) (show (4 : ℝ) ≠ 0 by norm_num)) hi
  let a (i : ℕ) := (R^(i+1))^2 * (moment z c 0 i - moment y c 0 i)
  let w (u : ℝ) := ∑ i ∈ range n, if u = f i then a i else 0
  have hw (i : ℕ) (hi : i ∈ range n) : w (f i) = a i := by
    simp [w, hf.eq_iff, hi]
  obtain ⟨j,hj,hm⟩ := he
  have hnz : ∃ u ∈ S, w u ≠ 0 := by
    refine ⟨f j, mem_image_of_mem f (mem_range.mpr hj), ?_⟩
    rw [hw j (mem_range.mpr hj)]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hR)) (sub_ne_zero.mpr hm)
  obtain ⟨b,hb,hvis⟩ := OrderWindow.visible S h0 w 0 hnz
  have hcard : S.card = n := (card_image_of_injective _ hf).trans (card_range n)
  refine ⟨b, hcard ▸ hb, ?_⟩
  have eq :
      score (fun i => (2 : ℝ)^b • z i) c R n - score (fun i => (2 : ℝ)^b • y i) c R n =
      ∑ u ∈ S, w u * u^(0+b) := by
    change (∑ i ∈ range n, (R^(i+1))^2 * moment (fun l => (2 : ℝ)^b • z l) c 0 i) -
        (∑ i ∈ range n, (R^(i+1))^2 * moment (fun l => (2 : ℝ)^b • y l) c 0 i) = _
    unfold S
    rw [← sum_sub_distrib, sum_image hf.injOn]
    apply sum_congr rfl
    intro i hi
    rw [hw i hi, scale_moment, scale_moment, zero_add]
    unfold a f
    rw [← mul_sub, ← sub_mul, mul_assoc]
  exact sub_ne_zero.mp (eq.symm ▸ hvis)

end BoundaryGram
end
