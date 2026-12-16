import MAISO4DenseSide
import MAISO4Selector
import MAISO4Contributions

/-! # Coherence caps for tied ReLU reconstruction, v1
The five sections retain separate universal quantifiers. In particular, the
existence of a finite critical-cap selector is not a piecewise-analyticity
claim about the whole frontier.
-/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

/-- Even the values at partition endpoints need not agree with the branch.
Only analyticity at the right endpoint and interior equality are required. -/
def Partition (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : Fin (n+1) → ℝ, StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
    ∀ i : Fin n, ∃ g : ℝ → ℝ, AnalyticAt ℝ g (a i.succ) ∧
      EqOn f g (Ioo (a i.castSucc) (a i.succ))

theorem Partition.extends_right {f : ℝ → ℝ} (h : Partition f) : Extension f := by
  obtain ⟨n,hn,a,ha,_,hr,hg⟩ := h
  cases n with
  | zero => exact absurd hn (lt_irrefl _)
  | succ n =>
    obtain ⟨g,hc,he⟩ := hg (Fin.last n)
    have hu := ha (Fin.castSucc_lt_succ (Fin.last n))
    rw [Fin.succ_last,hr] at hc he hu
    exact ⟨g,hc,by filter_upwards [Ioo_mem_nhdsLT hu] with u h using he h⟩

theorem no_finite_partition : ∀ᶠ q in small, ¬ Partition (P q) := by
  filter_upwards [fixed_density.1] with q h
  exact fun hp => h.2.2.2.2.2 hp.extends_right

#print axioms MAIS.O4.Rank.theorem1
#print axioms MAIS.O4.Rank.attainment
#print axioms MAIS.O4.Rank.proposition2
#print axioms MAIS.O4.Rank.bias_stationary
#print axioms MAIS.O4.Rank.matrix_stationary
#print axioms MAIS.O4.Rank.stress_trace
#print axioms MAIS.O4.Rank.stress_negative
#print axioms MAIS.O4.Rank.unique_block
#print axioms MAIS.O4.Rank.third_moment
#print axioms MAIS.O4.Rank.own_saving_integral
#print axioms MAIS.O4.Rank.trial_network
#print axioms MAIS.O4.Rank.trial_bound_all
#print axioms MAIS.O4.Dense.Pack.dense_bound
#print axioms MAIS.O4.Dense.dense_side
#print axioms MAIS.O4.Select.E.val_loss
#print axioms MAIS.O4.Select.selector
#print axioms MAIS.O4.Endpoint.high_sparse
#print axioms MAIS.O4.Endpoint.constrained_Q
#print axioms MAIS.O4.Endpoint.Approach.selected
#print axioms MAIS.O4.Endpoint.angular
#print axioms MAIS.O4.Endpoint.contributions
#print axioms MAIS.O4.Endpoint.variance_limit
#print axioms MAIS.O4.Endpoint.centered_limit
#print axioms MAIS.O4.Endpoint.clipping_limit
#print axioms MAIS.O4.Endpoint.residual_limit
#print axioms MAIS.O4.Endpoint.fixed_density
#print axioms MAIS.O4.Endpoint.no_finite_partition

end
end MAIS.O4.Endpoint
