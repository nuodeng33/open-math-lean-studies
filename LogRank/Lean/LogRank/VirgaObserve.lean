module

public import LogRank.VirgaClocks

/-! Bound the actual square on the doubled chart with a single additive terminal tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

variable {U V : Op Z h} {J : Type} [Fintype J] {C : Matrix (Key Z h) J ℝ}
    {D : ℝ}

section
variable {E L : Type} [Fintype E] [Fintype L]

private def unitM (E : Type) : Matrix E E ℝ := 1

private theorem unit_eq (E : Type) [DecidableEq E] : unitM E = 1 := by
  ext i j
  by_cases h : i = j <;> simp [unitM,Matrix.one_apply,h]

private theorem rest [DecidableEq E] {H : Matrix E L ℝ} {Z : Matrix E E ℝ}
    (hf : Shrink H ε Z) : (1-Z).PosSemidef := by
  rw [← unit_eq]
  exact shrink_neg hf

private theorem compare [DecidableEq E] {U V : Matrix E E ℝ} {c : ℝ}
    (ha : U.PosSemidef) (hb : V.PosSemidef)
    (h : ((2:ℝ) • (1 : Matrix E E ℝ) - U).PosSemidef)
    (hc : 1 ≤ c) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hu : (c • U + ε • (1 : Matrix E E ℝ) - V).PosSemidef)
    (p : Packet E) (d : ℕ) :
    Mica.score d 0 p V ≤ c^d * Mica.score d 0 p U +
      (d*ε) * ((2*c+1)^d * Mica.score d 0 p 1) := by
  rw [← unit_eq] at h hu ⊢
  exact score_cover ha hb h hc he he' hu p d

end

theorem twice_le (hf : Shrink A ε U) (hv : Shrink C δ V) :
    (U*Uᵀ+V).PosSemidef ∧ ((2:ℝ) • (1 : Op Z h)-(U*Uᵀ+V)).PosSemidef := by
  have h₀ : (1-U*Uᵀ).PosSemidef := by
    apply psd_of (by rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose])
    intro x
    rw [sub_mulVec,dotProduct_sub,one_mulVec,sub_nonneg]
    have hx := test_cov Uᵀ x
    rw [transpose_transpose] at hx
    rw [← hx,hf.symmetric]
    exact hf.short x
  have h₁ : (U*Uᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial U]
    exact posSemidef_self_mul_conjTranspose _
  refine ⟨h₁.add (shrink_pos hv),?_⟩
  rw [two_smul,show ∀ a b c : Op Z h, a+a-(b+c) = (a-b)+(a-c) from
    fun _ _ _ => by abel]
  exact h₀.add (rest hv)

theorem actual_field (hg : g (Jet.empty Z h) = 0)
    (hl : 1 ≤ α) (ht : t ≤ bandTime (N+1))
    (A : Matrix (Key Z h) I ℝ) (C : Matrix (Key Z h) J ℝ) (κ₀ κ₁ : ℝ) :
    let l := schedule A C κ₀ κ₁ N
    let r := √(h:ℝ)*α
    let U := AxisFlow.axes A
    let V := AxisFlow.axes C
    sqMean h (field g r U V (weights N l t) (tones l t)) ≤
      2^(15*h)*Mica.score h 0 (physicalPacket r g) (axisCov U V (weights N l t)) := by
  intro l r U V
  have hr : r^2 = h*α^2 := by
    unfold r
    rw [mul_pow,sq_sqrt (by positivity)]
  rw [← moved_one]
  have hu : Uᵀ * U = 1 := AxisFlow.axes_right_of A
  have hv : Vᵀ * V = 1 := AxisFlow.axes_right_of C
  have hs := moved_le_raw (letters_deep U V) (positive₁_pow Z h)
    (product_cost hu hv) (weights_ok l ht) (tones_ok l t) hr hl (pair₁ g) 1
  have he := raw_score ((pair₁_one g).trans hg) (letterWord 1) (fromCols U V)
    (weights N l t) h 0 r
  rw [packet_word,cols_letters,zero_add] at he
  rw [axisCov,he]
  exact hs

def paid (h N : ℕ) (t D : ℝ) :=
  2^(15*h) * (25^h * (exp h * D) +
    (h*Iris.tail N t) * (51^h * (exp h * (h+1))))

set_option maxHeartbeats 600000 in
theorem observable (hg : g (Jet.empty Z h) = 0)
    (hcap : en (dilate ((h:ℝ)*α) g) ≤ 1) (hl : 1 ≤ α)
    (hf : Shrink A (AxisFlow.ridge 1 κ₀ t) U) (hv : Shrink C (AxisFlow.ridge 2 κ₁ t) V)
    (h₀ : 0 < κ₀) (h₁ : 0 < κ₁) (ht : t ≤ bandTime (N+1)) (he : Iris.tail N t ≤ 1)
    (hb : Mica.score h 0 (physicalPacket (√(h:ℝ)*α) (concat g g)) (U*Uᵀ+V) ≤ exp h * D) :
    let l := schedule A C κ₀ κ₁ N
    sqMean h (field (concat g g) (√(h:ℝ)*α) (AxisFlow.axes A) (AxisFlow.axes C)
      (weights N l t) (tones l t)) ≤ paid h N t D := by
  have hz : concat g g (Jet.empty Z h) = 0 := by rw [concat_nil,hg,zero_mul]
  have hn : 0 ≤ Iris.tail N t := by unfold Iris.tail; positivity
  have ha := twice_le hf hv
  intro l
  apply (actual_field hz hl ht A C κ₀ κ₁).trans
  unfold paid
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (compare ha.1 (axisCov_pos (AxisFlow.axes A) (AxisFlow.axes C) (weights N l t)) ha.2 (by norm_num : (1:ℝ) ≤ 25)
    hn he (masks hf hv h₀ h₁ ht) _ h).trans
  rw [show (2:ℝ)*25+1=51 by norm_num]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bare_price hcap hl)
      (by positivity)) (by positivity))

end LogRank.Virga
