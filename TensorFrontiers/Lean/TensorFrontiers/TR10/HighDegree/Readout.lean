module

public import TensorFrontiers.TR10.HighDegree.Aligned
public import TensorFrontiers.TR10.HighDegree.Polarize

/-! A repeated slot action has an explicit sequence of symmetric power sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {T : Tensor d n}

namespace Frame

variable (F : Frame T r)

def readout (i : Fin d) (b : Space n) (v : Space r) (s : ℕ) : Powers n r :=
  (fun j => (F.l ᵥ* (F.B s)⁻¹) j * (F.B s *ᵥ v) j,
   fun j => (F.A s j i ⬝ᵥ b)⁻¹ • F.A s j i)

theorem raw_pow (s : ℕ) (i : Fin d) (b x : Space n) (q : ℕ) :
    (F.raw s i b x)^q =
      (F.B s)⁻¹ * diagonal (fun j => (F.ratio s i b x j)^q) * F.B s := by
  induction q with
  | zero =>
    simp only [pow_zero, diagonal_one, Matrix.mul_one]
    exact (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (F.regular s))).symm
  | succ q ih =>
    rw [pow_succ, ih, raw]
    have h : (F.B s) * (F.B s)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.regular s))
    rw [Matrix.mul_assoc ((F.B s)⁻¹ * _), ← Matrix.mul_assoc (F.B s),
      ← Matrix.mul_assoc (F.B s), h, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (F.B s)⁻¹, diagonal_mul_diagonal]
    simp only [pow_succ]

theorem readout_eq (i : Fin d) (b : Space n) (v : Space r) (s : ℕ) (x : Space n) :
    ev (powers d (F.readout i b v s)) (fun _ => x) =
      F.l ⬝ᵥ (F.raw s i b x)^d *ᵥ v := by
  rw [ev_powers, F.raw_pow, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [readout, Finset.prod_const, card_univ, Fintype.card_fin, mulVec_diagonal,
    smul_dotProduct, smul_eq_mul, ratio, div_eq_mul_inv]
  ac_rfl

end Frame

namespace System

variable {F : Frame T r} (S : System F) {i : Fin d}

/-- The diagonal moments of a fixed action are limits of actual power sums. -/
theorem readout_limit (hi : Available F i) (v : Space r) (x : Space n) :
    Tendsto (fun s => ev (powers d (F.readout i S.c v s)) (fun _ => x))
      atTop (𝓝 (F.l ⬝ᵥ (S.R i x)^d *ᵥ v)) := by
  have hc : Continuous fun w : Space r => F.l ⬝ᵥ w :=
    continuous_const.dotProduct continuous_id
  simp_rw [F.readout_eq]
  exact (hc.tendsto _).comp (mv_lim ((S.R_lim hi x).pow d) tendsto_const_nhds)

theorem transfer_diagonal (hs : Symmetric T) (hi : Available F i)
    (v : Space r) (he : ∀ x, ev T (fun _ => x) = F.l ⬝ᵥ (S.R i x)^d *ᵥ v) :
    SymBorder T r := by
  apply diagonal_limit hs (F.readout i S.c v)
  intro x
  rw [he]
  exact S.readout_limit hi _ _

end System

end TensorFrontiers.TR10.HighDegree
