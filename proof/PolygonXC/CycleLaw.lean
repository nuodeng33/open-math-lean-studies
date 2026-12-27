module

public import PolygonXC.Cycle
public import PolygonXC.Ledger

/-! Explicit potentials on a cut from bounds on the block widths. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC

section Local

variable {I : Type} [LinearOrder I]

private theorem cut_of_bounds (C : I → I → ℝ) (hpos : ∀ i j, 0 < C i j)
    (W : I → ℝ) (hw : ∀ i, 0 < W i)
    (ha : ∀ i t j, i ≤ t → t < j → W t ≤ C i j * W i)
    (hb : ∀ l t k, l ≤ t → t < k → W t ≤ C k l * W k)
    (hc : ∀ i j l, i < j → l < j → W (max i l) ≤ C i j * C j l * W i)
    (i j : I) (hij : i < j) :
    Cycle.Payment C i j (C i j) := by
  refine ⟨?_, fun k => if k ≤ i then 1 else if k = j then 1 / C i j else W i / W k,
    ?_, ?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ (hw i)).mp
    rw [one_mul]
    exact ha i i j le_rfl hij
  · intro k
    dsimp only
    split
    · exact zero_lt_one
    split
    · exact div_pos zero_lt_one (hpos i j)
    · exact div_pos (hw i) (hw k)
  · intro l hl
    dsimp only
    rw [ite_eq_left hl]
  · intro k hik hkj
    dsimp only
    rw [ite_eq_right hik.not_ge]
    rcases hkj.eq_or_lt with rfl | hkj
    · rw [ite_eq_left rfl, mul_div_cancel₀ _ (hpos _ _).ne']
    · rw [ite_eq_right hkj.ne, ← mul_div_assoc]
      apply (le_div_iff₀ (hw k)).mpr
      rw [one_mul]
      exact ha i k j hik.le hkj
  · intro k l hik hkj hlk
    dsimp only
    rw [ite_eq_right hik.not_ge]
    rcases hkj.eq_or_lt with rfl | hkj
    · rw [ite_eq_left rfl]
      have h := hc i k l hik hlk
      rcases le_or_gt l i with hli | hil
      · rw [max_eq_left hli] at h
        rw [ite_eq_left hli, mul_one]
        apply (div_le_iff₀ (hpos i k)).mpr
        rw [mul_comm]
        apply (mul_le_mul_iff_left₀ (hw i)).mp
        rw [one_mul]
        exact h
      · rw [max_eq_right hil.le] at h
        rw [ite_eq_right hil.not_ge, ite_eq_right hlk.ne, ← mul_div_assoc]
        apply (div_le_div_iff₀ (hpos i k) (hw l)).mpr
        rw [one_mul]
        exact h.trans_eq (by ac_rfl)
    · rw [ite_eq_right hkj.ne]
      rcases le_or_gt l i with hli | hil
      · rw [ite_eq_left hli, mul_one]
        exact (div_le_iff₀ (hw k)).mpr (hb l i k hli hik)
      · rw [ite_eq_right hil.not_ge, ite_eq_right (hlk.trans hkj).ne, ← mul_div_assoc]
        apply (div_le_div_iff₀ (hw k) (hw l)).mpr
        exact (mul_le_mul_of_nonneg_left (hb l l k le_rfl hlk) (hw i).le).trans_eq
          (by ac_rfl)

private theorem crossed_rescale {u v w z a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : u * v ≤ w * z) :
    (u * a / c) * (v * b / d) ≤ (w * b / c) * (z * a / d) := by
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_pos hc hd).le
  calc
    u * a * (v * b) = u * v * (a * b) := by ac_rfl
    _ ≤ w * z * (a * b) := mul_le_mul_of_nonneg_right h (mul_pos ha hb).le
    _ = w * b * (z * a) := by ac_rfl

private theorem mirror_comparisons (C : I → I → ℝ)
    (hup : ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d)
    (hdn : ∀ a b c d, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b) :
    (∀ a b c d : Iᵒᵈ, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d) ∧
    (∀ a b c d : Iᵒᵈ, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b) := by
  constructor
  · intro a b c d hab hbc hcd
    exact (mul_comm _ _).le.trans ((hdn d c b a hcd hbc hab).trans_eq (mul_comm _ _))
  · intro a b c d hab hbc hcd
    exact (mul_comm _ _).le.trans ((hup d c b a hcd hbc hab).trans_eq (mul_comm _ _))

end Local

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Convert a system of block-wise prices to positive row weights. -/
theorem price_scaling (C : I → I → ℝ)
    (hpos : ∀ i j, 0 < C i j) (hdiag : ∀ i, C i i = 1)
    (hup : ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d)
    (hdn : ∀ a b c d, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b)
    (h : Price C) :
    ∃ α : I → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
  obtain ⟨W, hw, ha, hb, hc⟩ := h
  have he := cut_of_bounds C hpos W hw ha hb hc
  exact cycle_scaling C hpos hdiag hup hdn
    (fun i j hij => (he i j hij).1) (fun i j hij => (he i j hij).2)

/-- Reversing the linear order exchanges the two four-point comparisons. -/
theorem price_mirror (C : I → I → ℝ)
    (hpos : ∀ i j, 0 < C i j) (hdiag : ∀ i, C i i = 1)
    (hup : ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d)
    (hdn : ∀ a b c d, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b)
    (h : Price (fun i j : Iᵒᵈ => C i j)) :
    ∃ α : I → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
  obtain ⟨hu, hd⟩ := mirror_comparisons C hup hdn
  exact price_scaling (I := Iᵒᵈ) C hpos hdiag hu hd h

/-- Transpose the costs with a positive diagonal rescaling. The potential
    for the original costs is obtained by taking reciprocals. -/
theorem price_transpose (C : I → I → ℝ)
    (hpos : ∀ i j, 0 < C i j) (hdiag : ∀ i, C i i = 1)
    (hup : ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d)
    (hdn : ∀ a b c d, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b)
    (H : I → ℝ) (hp : ∀ i, 0 < H i) (h : Price (fun i j => C j i * H j / H i)) :
    ∃ α : I → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
  let T : I → I → ℝ := fun i j => C j i * H j / H i
  have tp : ∀ i j, 0 < T i j := fun i j =>
    div_pos (mul_pos (hpos j i) (hp j)) (hp i)
  have td : ∀ i, T i i = 1 := by
    intro i
    unfold T
    rw [hdiag, one_mul, div_self (hp i).ne']
  have tu : ∀ a b c d, a < b → b < c → c < d → T a d * T b c ≤ T a c * T b d := by
    intro a b c d hab hbc hcd
    exact crossed_rescale (hp d) (hp c) (hp a) (hp b)
      ((mul_comm _ _).le.trans (hdn a b c d hab hbc hcd))
  have tl : ∀ a b c d, a < b → b < c → c < d → T c b * T d a ≤ T c a * T d b := by
    intro a b c d hab hbc hcd
    exact crossed_rescale (hp b) (hp a) (hp c) (hp d)
      ((mul_comm _ _).le.trans (hup a b c d hab hbc hcd))
  obtain ⟨α, hα, hT⟩ := price_scaling T tp td tu tl h
  refine ⟨fun i => 1 / (H i * α i),
    fun i => div_pos zero_lt_one (mul_pos (hp i) (hα i)), ?_⟩
  intro i j
  dsimp only
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (mul_pos (hp i) (hα i)) (mul_pos (hp j) (hα j))).mpr
  have hij := hT j i
  unfold T at hij
  rw [div_mul_eq_mul_div] at hij
  have hn := (le_div_iff₀ (hp j)).mp hij
  rw [one_mul, mul_comm (H j), ← mul_assoc]
  exact hn

/-- Both the reversed order and the scaled transpose may be used at once. -/
theorem reverse_scaling (C : I → I → ℝ)
    (hpos : ∀ i j, 0 < C i j) (hdiag : ∀ i, C i i = 1)
    (hup : ∀ a b c d, a < b → b < c → c < d → C a d * C b c ≤ C a c * C b d)
    (hdn : ∀ a b c d, a < b → b < c → c < d → C c b * C d a ≤ C c a * C d b)
    (H : I → ℝ) (hp : ∀ i, 0 < H i) (h : Price (reverseCost C H)) :
    ∃ α : I → ℝ, (∀ i, 0 < α i) ∧ ∀ i j, α i ≤ C i j * α j := by
  obtain ⟨hu, hd⟩ := mirror_comparisons C hup hdn
  exact price_transpose (I := Iᵒᵈ) C hpos hdiag hu hd H hp h

end PolygonXC
