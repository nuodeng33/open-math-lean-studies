module

public import LogRank.SignalTilt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Optimizing a bilinear score with two relative entropy penalties
over all product laws, including boundary points of both simplices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {u : X → ℝ} {v : Y → ℝ}

theorem uniform (X : Type) [Fintype X] : Law (1 : X → ℝ) :=
  ⟨fun _ => zero_le_one,by simp⟩

theorem compact (X : Type) [Fintype X] : IsCompact {u : X → ℝ | Law u} := by
  let M : X → ℝ := fun _ => Fintype.card X
  have he : {u : X → ℝ | Law u} =
      Set.Icc 0 M ∩ {u | (∑ i, u i) = (Fintype.card X:ℝ)} := by
    ext p
    constructor
    · intro hp
      change Law p at hp
      refine ⟨⟨hp.pos,fun i => ?_⟩,hp.total⟩
      exact (single_le_sum (f := p) (fun j _ => hp.pos j) (mem_univ i)).trans_eq hp.total
    exact fun hp => ⟨hp.1.1,hp.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem continuous_div (X : Type) [Fintype X] : Continuous (@div X _) := by
  unfold div
  exact (continuous_finsetSum _ fun i _ =>
    Real.continuous_mul_log.comp (continuous_apply i)).div_const _

def expectation (W : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :=
  mass (pair u v * W)/area X Y

def value (W : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :=
  expectation W u v - 4*(div u+div v)

structure Opt (W : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) : Prop where
  left : Law u
  right : Law v
  best : ∀ p q, Law p → Law q → value W p q ≤ value W u v

theorem optimize (W : X → Y → ℝ) : ∃ u v, Opt W u v := by
  let F : (X → ℝ) × (Y → ℝ) → ℝ := fun z => value W z.1 z.2
  have hc : Continuous F := by
    unfold F value
    refine Continuous.sub ?_ (continuous_const.mul
      (((continuous_div X).comp continuous_fst).add ((continuous_div Y).comp continuous_snd)))
    unfold expectation mass box pair
    simp only [Pi.mul_apply]
    refine Continuous.div_const (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_) _
    exact (((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)).mul continuous_const
  obtain ⟨⟨p,q⟩,hp,hh⟩ := ((compact X).prod (compact Y)).exists_isMaxOn
    ⟨(1,1),uniform _,uniform _⟩ hc.continuousOn
  refine ⟨p,q,hp.1,hp.2,fun a b ha hb => ?_⟩
  exact hh (a := (a,b)) ⟨ha,hb⟩

end LogRank.Signal
