module

public import LogRank.EquinoxSides
public import LogRank.Willow

/-! The selected sign table already has a full exact factorization at twice its own normalized nuclear norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

theorem Tied.price (h : Tied f L U T x y) (hl : 2 ≤ L) :
    Blend.Price (Paths.signed (cut f U T)) (2*norm f U T) := by
  have he : 1+2/L ≤ 2 := by
    have hz := div_le_one_of_le₀ hl h.peak.pos.le
    linarith only [hz]
  let v := norm f U T
  have hv : 0 < v := norm_pos f h.row h.col
  have ht : √2 ≠ 0 := by positivity
  refine ⟨H,inferInstance,fun i => (√2)⁻¹ • x i,fun j => (√2*v) • y j,?_,?_,?_⟩
  · intro i
    rw [Square.en_factor,inv_pow,Real.sq_sqrt (by norm_num),inv_mul_le_iff₀ (by norm_num),mul_one]
    exact (h.first _ i.2).trans he
  · intro j
    rw [Square.en_factor]
    apply (mul_le_mul_of_nonneg_left ((h.second _ j.2).trans he) (sq_nonneg (√2*v))).trans_eq
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    unfold v
    ring
  intro i j
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h.pair _ i.2 _ j.2]
  change (√2)⁻¹ * (√2 * v * (v⁻¹ * Paths.signed f i j)) = Paths.signed f i j
  field_simp

theorem Resistant.full [Fintype X] [Fintype Y] {b m : ℕ}
    (h : Resistant f b m) : m < detCommComplexity f := by
  have hs := h univ univ (by simp; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    (by simp; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  exact hs.trans_le ((computes_min f).pullInputs
    (Subtype.val : ↥(univ : Finset X) → X) (Subtype.val : ↥(univ : Finset Y) → Y)).cost_le

end LogRank.Equinox
