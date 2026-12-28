import GramCombined

/-! Two diagonal Gram systems on the same coordinate space. They share
a zero row and their weights. The two sets of diagonal values split the
geometric progression into even and odd exponents. -/

open Matrix Finset
open scoped Classical
noncomputable section
namespace BoundaryGram

private def atomRows (s side : ℕ) (i : Fin (2*s+1)) : Fin (2*s+1) → ℝ :=
  if i.val < 2*s ∧ i.val % 2 = side then Pi.single i ((2 : ℝ)^i.val) else 0

private theorem atom_off (s side : ℕ) (i l : Fin (2*s+1)) (hne : i ≠ l) :
    atomRows s side i ⬝ᵥ atomRows s side l = 0 := by
  unfold atomRows
  split_ifs <;> simp [Pi.single_eq_of_ne hne.symm]

private theorem atom_self (s side : ℕ) (i : Fin (2*s+1)) :
    atomRows s side i ⬝ᵥ atomRows s side i =
      if i.val < 2*s ∧ i.val % 2 = side then (4 : ℝ)^i.val else 0 := by
  unfold atomRows
  split
  · rw [single_dotProduct, Pi.single_eq_same, ← mul_pow]
    norm_num
  · simp

private theorem atom_entries (s side : ℕ) (hs : side < 2) :
    entries (atomRows s side) = (range s).image (fun l => (4 : ℝ)^(2*l+side)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hne, hm⟩ := mem_erase.mp hv
    obtain ⟨⟨i, l⟩, _, hi⟩ := mem_image.mp hm
    change atomRows s side i ⬝ᵥ atomRows s side l = v at hi
    have hil : i = l := by
      by_contra h
      exact hne (hi.symm.trans (atom_off s side i l h))
    subst l
    rw [atom_self] at hi
    split at hi
    · rename_i h
      refine mem_image.mpr ⟨i.val / 2, mem_range.mpr (by omega), ?_⟩
      rw [show 2 * (i.val / 2) + side = i.val by omega, hi]
    · exact (hne hi.symm).elim
  intro hv
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
  have hls := mem_range.mp hl
  let i : Fin (2*s+1) := ⟨2*l+side, by omega⟩
  have hi : i.val < 2*s ∧ i.val % 2 = side := by
    change 2*l+side < 2*s ∧ (2*l+side) % 2 = side
    omega
  refine mem_erase.mpr ⟨pow_ne_zero _ (by norm_num), mem_image.mpr ⟨(i,i), mem_univ _, ?_⟩⟩
  change atomRows s side i ⬝ᵥ atomRows s side i = (4 : ℝ)^i.val
  rw [atom_self, ite_eq_left hi]

private theorem atom_card (s side : ℕ) (hs : side < 2) :
    (entries (atomRows s side)).card = s := by
  have hinj : Function.Injective (fun l : ℕ => (4 : ℝ)^(2*l+side)) := by
    intro i j h
    have he : 2*i+side = 2*j+side :=
      (pow_right_strictMono₀ (show (1 : ℝ) < 4 by norm_num)).injective h
    omega
  rw [atom_entries s side hs, card_image_of_injective _ hinj, card_range]

private theorem atom_moment (s side : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    moment (atomRows s side) (fun i => Real.sqrt (w i.val)) 0 j =
       ∑ i ∈ range (2*s), if i % 2 = side then w i * ((4 : ℝ)^(j+1))^i else 0 := by
  simp only [moment, reading_eq, zero_add]
  have row (i : Fin (2*s+1)) :
      (∑ l, Real.sqrt (w i.val) * Real.sqrt (w l.val) *
        (atomRows s side i ⬝ᵥ atomRows s side l)^(j+1)) =
      if i.val < 2*s ∧ i.val % 2 = side then
        w i.val * ((4 : ℝ)^(j+1))^i.val else 0 := by
    rw [Fintype.sum_eq_single i]
    · rw [← sq, Real.sq_sqrt (hw _), atom_self]
      split
      · rw [← pow_mul, ← pow_mul, Nat.mul_comm i.val (j+1)]
      · simp
    intro l h
    rw [atom_off s side i l h.symm, zero_pow (Nat.succ_ne_zero _), mul_zero]
  simp_rw [row]
  rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range]
  simp only [Fin.val_last, lt_self_iff_false, false_and, ite_false, add_zero]
  apply sum_congr rfl
  intro i _
  simp only [Fin.val_castSucc, i.isLt, true_and]

/-- Both Gram matrices have exactly s distinct nonzero entries, regardless
of vanishing weights. The last index is a zero row in both systems. -/
theorem diagonal_pair_exact (s : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ z y : Fin (2*s+1) → Fin (2*s+1) → ℝ, ∃ c : Fin (2*s+1) → ℝ,
      (∃ a, z a = 0 ∧ y a = 0) ∧ (entries z).card = s ∧ (entries y).card = s ∧
      ∀ j, moment z c 0 j - moment y c 0 j =
        ∑ i ∈ Finset.range (2*s), w i * (-(4:ℝ)^(j+1))^i := by
  refine ⟨atomRows s 0, atomRows s 1, fun i => Real.sqrt (w i.val),
    ⟨Fin.last (2*s), ?_⟩, atom_card s 0 (by decide), atom_card s 1 (by decide), ?_⟩
  · simp [atomRows]
  intro j
  rw [atom_moment s 0 w hw, atom_moment s 1 w hw, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i % 2 = 0
  · rw [ite_eq_left hi, ite_eq_right (show i % 2 ≠ 1 by omega), sub_zero,
      (Nat.even_iff.mpr hi).neg_pow]
  have ho : i % 2 = 1 := by omega
  rw [ite_eq_right hi, ite_eq_left ho, zero_sub, (Nat.odd_iff.mpr ho).neg_pow, mul_neg]

theorem diagonal_pair (s : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ z y : Fin (2*s+1) → Fin (2*s+1) → ℝ, ∃ c : Fin (2*s+1) → ℝ,
      (∃ a, z a = 0 ∧ y a = 0) ∧ (entries z).card ≤ s ∧ (entries y).card ≤ s ∧
      ∀ j, moment z c 0 j - moment y c 0 j =
        ∑ i ∈ Finset.range (2*s), w i * (-(4:ℝ)^(j+1))^i := by
  obtain ⟨z, y, c, ha, hz, hy, hm⟩ := diagonal_pair_exact s w hw
  exact ⟨z, y, c, ha, hz.le, hy.le, hm⟩

end BoundaryGram
end
