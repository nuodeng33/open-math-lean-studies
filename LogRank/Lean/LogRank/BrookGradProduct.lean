module

public import LogRank.BrookGradUnit

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.GradProof

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem expand_product (hf : Within k F) :
    ∀ {m u v : ℕ} {G H J : FieldOf I}, Within m G → Within u H → Within v J →
      k+v ≤ d → u+m ≤ d →
      collect (merged d G J) k F H = bracket d (F*J) (H*G) := by
  refine hf.by_letter (fun l U => ∀ {m u v : ℕ} {G H J : FieldOf I},
    Within m G → Within u H → Within v J → l+v ≤ d → u+m ≤ d →
    collect (merged d G J) l U H = bracket d (U*J) (H*G)) ?_ ?_ ?_
  · intro l c m u v G H J hg hh hj hl hu
    have he : (fun _ => (c:ℂ)) * J = (c:ℂ) • J := by
      funext g
      rfl
    rw [collect_const (lin_merged _ _ _),merged_one hg hh (by omega) (hj.mono (by omega)),
      he,bracket_smul_left,bracket_symm]
  · intro l U V hi hj ii ij m u v G H J hg hh hx hl hu
    rw [((lin_merged d G J).collect l).add hi hj,ii hg hh hx hl hu,
      ij hg hh hx hl hu,add_mul,bracket_add_left]
  intro l U i hi ih m u v G H J hg hh hj hl hu
  rw [collect_create (lin_merged d G J) i hi hh,
    gate_merged i hi (by omega) (hg.mono (by omega)) hh J,
    ih (hg.part i) hh hj (by omega) (by omega),
    ih hg (hh.part i) hj (by omega) (by omega),
    mul_assoc (variableAt i) U J,
    creation_adjoint i (hi.mul hj) (hh.mul hg) (by omega) hu,
    part_mul i hh hg,bracket_add_right,add_comm]

theorem expand_square (hf : Within k F) (hg : Within m G) (hk : k+m ≤ d) :
    collect (merged d G G) k F F = sqMean d (F*G) :=
  (expand_product hf hg hf hg hk hk).trans (bracket_self _ _)

theorem layers_nonneg {B : Pairing I} (hb : ∀ U, 0 ≤ B U U) (n : ℕ) (F : FieldOf I) :
    0 ≤ layers B n F F := by
  induction n generalizing F with
  | zero => exact hb F
  | succ n ih => rw [layers_succ]; exact sum_nonneg fun _ _ => ih _

theorem merged_nonneg (d : ℕ) (G F : FieldOf I) : 0 ≤ merged d G G F F := by
  unfold merged collect
  refine sum_nonneg fun t _ => mul_nonneg (by positivity) (layers_nonneg ?_ t _)
  exact fun U => mul_self_nonneg (bracket d F U)

end LogRank.Square.Fast.Brook.GradProof
