module

public import LogRank.CanopyCompact
public import LogRank.BeaconMasked

/-! A linear certificate for each entry of the selected ordinary Boolean table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

omit [Fintype X] [Fintype Y] in
theorem cheap (h : Canopy.Fit f U T c x y) (hu : (c⁻¹)^2 ≤ (u:ℝ))
    (i : U) (j : T) :
    Angle.Cheap u (fun i : U => fun j : T => f i j) (fun i : U => x i) i j := by
  let a := (Paths.signed f i j / (2*c)) • y j
  have hs : Paths.signed f i j ^ 2 = 1 := by
    cases he : f i j <;> simp [Paths.signed,he]
  have hc := h.pos
  refine ⟨2,Angle.linearWord a,?_,?_,?_⟩
  · rw [Angle.word_norm]
    apply add_le_add le_rfl
    change en a ≤ _
    unfold a
    rw [Square.en_factor]
    apply (mul_le_of_le_one_right (sq_nonneg _) (h.right j j.2)).trans
    rw [div_pow,hs,mul_pow]
    apply le_trans _ hu
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left
      (sq_nonneg c) (by norm_num))
  · rw [Angle.word_read,sub_self,add_zero]
  intro k hk
  have hd : Paths.signed f k j = - Paths.signed f i j := by
    change f k j ≠ f i j at hk
    cases he : f k j <;> cases he' : f i j <;> simp [Paths.signed,he,he'] at hk ⊢
  rw [Angle.word_read]
  dsimp only [a]
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    h.value k k.2 j j.2,h.value i i.2 j j.2,hd]
  field_simp
  linarith only [hs]

end LogRank.CanopyEasy
