module

public import LogRank.RiverRobust

/-! A small nuclear value on a tied pair computes the entire selection cheaply. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


theorem present (h : Tied f L U T x y) (hl : 2 ≤ L) :
    Canopy.Fit f U T ((2 * Equinox.norm f U T)⁻¹) (half x) (half y) := by
  have hv := norm_pos f h.row h.col
  have he : 1+2/L ≤ 2 := by linarith only [div_le_one_of_le₀ hl h.peak.pos.le]
  refine ⟨h.row,h.col,by positivity,fun i hi => half_norm ((h.first i hi).trans he),
    fun j hj => half_norm ((h.second j hj).trans he),?_⟩
  intro i hi j hj
  rw [half,half,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,sq_sqrt (by norm_num),h.pair i hi j hj,mul_inv,mul_assoc]

theorem amplitude [Fintype Y] {d : ℕ} (hf : (LogRankConjecture.commMatrix f).rank ≤ r)
    (h : Tied f L U T x y) (hl : 2 ≤ L)
    (hd : SignTest.total (2*d) 0 r < LogRankConjecture.detCommComplexity (Subtable.cut f U T)) :
    (d:ℝ) < Equinox.norm f U T := by
  by_contra! he
  apply hd.not_ge (CanopyEasy.fit_protocol (present h hl) hf ?_)
  rw [inv_inv,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end LogRank.River
