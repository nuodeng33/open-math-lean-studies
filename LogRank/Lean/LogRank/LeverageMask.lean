module

public import LogRank.SubspaceFrame

/-! A common encoding for arbitrary functions in a subspace.
Normalize nonzero rows of its frame. A distinct vector may
witness each cell. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}

def Frame.points (F : Frame V₀) (u : ℕ) (i : X) :=
  (√(u:ℝ) / √(F.lev i)) • F.B i

theorem Frame.radius (F : Frame V₀) (u : ℕ) (i : X) :
    F.points u i ⬝ᵥ F.points u i ≤ u := by
  rw [points,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    div_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (F.nonneg i)]
  change (u:ℝ) / F.lev i * F.lev i ≤ u
  rcases (F.nonneg i).eq_or_lt with h|h
  · simp [← h]
  exact (div_mul_cancel₀ _ h.ne').le

def Shows (f : X → Y → Bool) (F : Frame V₀) (u : ℕ) (x : X) (y : Y) :=
  ∃ v ∈ V₀, (v : X → ℝ) x ≠ 0 ∧ (∀ i, f i y ≠ f x y → v i = 0) ∧
    F.lev x * (v ⬝ᵥ v) ≤ (u:ℝ)^2 * (v x)^2

omit [Fintype Y] in
theorem Shows.cheap {x : X} {y : Y} {F : Frame V₀} (hu : 0 < u)
    (h : Shows f F u x y) : Cheap u f (F.points u) x y := by
  obtain ⟨v,hv,hx,he,hh⟩ := h
  have ht : 0 < F.lev x :=
    pos_of_mul_pos_left ((sq_pos_of_ne_zero hx).trans_le (F.eval_sq hv x)) (nn _)
  have hp : 0 < (u:ℝ) := by exact_mod_cast hu
  let a := (√(F.lev x)/(√(u:ℝ)*v x)) • (F.Bᵀ *ᵥ v)
  apply cheap_linear a
  · unfold a
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,F.bill hv,← mul_assoc,
      ← sq,div_pow,mul_pow,sq_sqrt ht.le,sq_sqrt hp.le,div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos hp (sq_pos_of_ne_zero hx))]
    linarith only [hh]
  · unfold a
    rw [Frame.points,smul_dotProduct,dotProduct_smul,F.evaluate hv,smul_eq_mul,smul_eq_mul]
    field_simp
  intro i hi
  unfold a
  rw [Frame.points,smul_dotProduct,dotProduct_smul,F.evaluate hv,he i hi,smul_zero,smul_zero]

theorem population_le {P Q : X → Y → Prop} (h : ∀ x y, P x y → Q x y) :
    population P ≤ population Q := by
  classical
  unfold population
  apply sum_le_sum
  intro y _
  exact card_le_card (fun x hx => mem_filter.mpr
    ⟨mem_univ _,h x y (mem_filter.mp hx).2⟩)

theorem sparse_shows (hu : 0 < u) (hf : ¬Rich u f) (F : Frame V₀)
    (hd : finrank ℝ V₀ ≤ 2^u) :
    2^u * population (Shows f F u) < Fintype.card X * Fintype.card Y := by
  by_contra! he
  exact hf ⟨_,F.points u,hd,F.radius _,he.trans
    (Nat.mul_le_mul_left _ (population_le fun x y h => h.cheap hu))⟩

end LogRank.Angle
