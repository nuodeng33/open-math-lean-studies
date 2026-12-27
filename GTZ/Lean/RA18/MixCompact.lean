module

public import RA18.MixDistribution
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Compact sets of successful relative laws and a continuous path of normalized tests. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {p : Choice n r → ℝ} {t : ℝ}

def curve (F : Table n r) (i : Fin n) (s : ℝ) : Table n r :=
  move F i (s^2) (sq_nonneg _)

theorem start (F : Table n r) (i : Fin n) : curve F i 0 = F := by
  cases F
  simp [curve,move,step]

theorem curve_continuous (F : Table n r) (i : Fin n) :
    Continuous fun s : ℝ => (curve F i s).f := by
  change Continuous fun s : ℝ => fun J => step i (F.f J) (s^2)
  unfold step;fun_prop

theorem simplex_closed (n r : ℕ) :
    IsClosed {p : Choice n r → ℝ | Prob p} := by
  change IsClosed ({p : Choice n r → ℝ | ∀ J, 0 ≤ p J} ∩ {p | ∑ J, p J = 1})
  refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_le continuous_const (continuous_apply J)

theorem simplex_compact (n r : ℕ) :
    IsCompact {p : Choice n r → ℝ | Prob p} := by
  refine (isCompact_Icc (a := (0 : Choice n r → ℝ)) (b := 1)).of_isClosed_subset
    (simplex_closed n r) ?_
  intro p hp
  exact ⟨hp.1,fun J => (single_le_sum (fun K (_ : K ∈ univ) => hp.1 K)
    (mem_univ J)).trans_eq hp.2⟩

theorem winning_compact (V : Frame n r) (t : ℝ) (F : Table n r) :
    IsCompact (winning V t F) := by
  change IsCompact ({p | Prob p} ∩ {p | succeeds V t F.f p})
  refine (simplex_compact n r).inter_right ?_
  unfold succeeds
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)

theorem graph_closed (V : Frame n r) (t : ℝ) (F : Table n r) (i : Fin n) :
    IsClosed {z : ℝ × (Choice n r → ℝ) | z.2 ∈ winning V t (curve F i z.1)} := by
  change IsClosed (Prod.snd ⁻¹' {p : Choice n r → ℝ | Prob p} ∩
    {z : ℝ × (Choice n r → ℝ) | succeeds V t (curve F i z.1).f z.2})
  refine IsClosed.inter ((simplex_closed n r).preimage continuous_snd) ?_
  unfold succeeds
  rw [Set.ofPred_forall]
  have ha (J : Choice n r) : Continuous fun s => (curve F i s).f J :=
    (continuous_apply J).comp (curve_continuous F i)
  have hb (J : Choice n r) (j : Fin n) :
      Continuous fun s => mass ((curve F i s).f J) j := by
    unfold mass
    exact Continuous.div (by fun_prop)
      (show Continuous fun s => sq ((curve F i s).f J) by unfold sq;fun_prop)
      (fun s => (pos_sq ((curve F i s).nz J)).ne')
  have hc (J : Choice n r) : Continuous fun s => output V ((curve F i s).f J) := by
    unfold output sq
    exact Continuous.div (by fun_prop) (by fun_prop) (fun s => (pos_sq ((curve F i s).nz J)).ne')
  refine isClosed_iInter (fun j => isClosed_le ?_ ?_)
  · exact continuous_const.mul (continuous_finsetSum _ fun J _ =>
      ((continuous_apply J).comp continuous_snd).mul ((hb J j).comp continuous_fst))
  exact continuous_finsetSum _ fun J _ =>
    ((continuous_apply J).comp continuous_snd).mul ((hc J).comp continuous_fst)

end RA18.Weight.Mixture
