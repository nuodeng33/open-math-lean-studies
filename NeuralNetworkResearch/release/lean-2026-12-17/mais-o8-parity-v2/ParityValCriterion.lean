import ParityValLift
import ParityValRepeat
/-! B.6: exclude the two finite obstructions over the reals, uniformly
even when both the point on the cut and the scalar z depend on η. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open Filter Hyperreal
open scoped Topology

variable {A : ℝ → ℝ}

theorem cut_criterion (hA : Tendsto A (𝓝 0) (𝓝 0)) (hne : ∀{η}, 0<η → A η≠0) :
    CutCriterion A := by
  intro ℓ _ G E U V p q n H hn
  by_contra bad
  obtain ⟨η,hη,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  push_neg at hbad
  have hp : ∀i, 0<η i := fun i => (hbad i).1
  choose z x y hx hy hx₁ hy₁ hxw hyw hxy using fun i => (hbad i).2
  have ht := seq_transcendental (hA.comp hη) (fun i => hne (hp i))
  have h := H.cut (z:=ofSeq z) ht hn (fromV_cut hx) (fromV_cut hy)
    (fromV_first hx₁) (fromV_first hy₁)
    (by rw [fromV_walk]; exact fromV_cut hxw) (by rw [fromV_walk];exact fromV_cut hyw)
  obtain ⟨i,hi⟩ := fromV_eq_at h
  exact hxy i hi

theorem loop_criterion (hA : Tendsto A (𝓝 0) (𝓝 0)) (hne : ∀{η}, 0<η → A η≠0) :
    LoopCriterion A := by
  intro ℓ _ D G E U V p q p' q' n m H H' hn hm hD hw hw' h1 h2 hv
  by_contra bad
  obtain ⟨η,hη,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  push_neg at hbad
  have hp : ∀i, 0<η i := fun i => (hbad i).1
  choose z x hfirst hx ha hl hl' using fun i => (hbad i).2
  have ht := seq_transcendental (hA.comp hη) (fun i => hne (hp i))
  have hD' : (D:ℝ*)≠0 := Int.cast_ne_zero.mpr hD
  exact H.no_distinct (z:=ofSeq z) H' ht hn hm hD' hw hw' h1 h2 hv
    (fromV_hit hfirst) (fromV_cut hx) (fromV_first ha)
    (fromV_returns (z:=z) (t:=A ∘ η) hl)
    (fromV_returns (z:=z) (t:=A ∘ η) (fun i => (hl' i).1))

#print axioms cut_criterion
#print axioms loop_criterion
end MAIS.CoinLine.Parity.Val
