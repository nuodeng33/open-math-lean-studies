import ParityChartC2Weights

/-! # Assembly of the C.6 local interface from explicit physical Lipschitz data. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem inverse_continuous_on_slab {ι : Type} {D : Dynamics ι} {C κ : ℝ}
    (c : InverseControl D C κ) (a : ι) : ContinuousOn (D.inv a) (slab D) := by
  let K : ℝ≥0 := ⟨2*C+κ,add_nonneg (mul_nonneg (by norm_num) c.hC) c.h0⟩
  apply (LipschitzOnWith.of_dist_le_mul (K:=K) ?_).continuousOn
  intro u hu v hv
  have hR : dist u.1 v.1 ≤ dist u v := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hS : dist u.2.1 v.2.1 ≤ dist u v := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hX : dist u.2.2 v.2.2 ≤ dist u v := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine (c.lip a u v hu hv).trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add hR hS) c.hC)
    (mul_le_mul_of_nonneg_left hX c.h0)).trans_eq ?_)
  change _ = (2*C+κ)*dist u v
  ring

theorem history_local_of_estimates {ι : Type} {D : Dynamics ι} {C κ ε : ℝ}
    (c : InverseControl D C κ) (he : 0 ≤ ε) (hw : D.w≤1)
    (hq : D.ρ*D.w+ε≤D.w*(D.k*D.θ)) (hS : ε≤D.w*(D.k-D.θ))
    (hW : 2*C*D.w+κ*D.θ≤D.k)
    (hR : ∀ a u, u ∈ slab D → D.rad a u ∈ Icc 0 (u.1*D.ρ))
    (hd : ∀ a u, u ∈ slab D → |D.drift a u|≤D.A*(1-D.ρ^2)*u.1^2)
    (hm : ∀ a u, u ∈ slab D → D.inv a u ∈ D.box)
    (hr : ∀ a u, u ∈ slab D → D.F a (u.1,u.2.1,D.inv a u)=u.2.2)
    (hl : ∀ a u, u ∈ slab D → D.F a u ∈ D.box → D.inv a (u.1,u.2.1,D.F a u)=u.2.2)
    (hcR : ∀ a, ContinuousOn (D.rad a) (slab D))
    (hcD : ∀ a, ContinuousOn (D.drift a) (slab D))
    (hL : ∀ a u v, u ∈ slab D → v ∈ slab D →
      dist (D.rad a u) (D.rad a v) ≤ D.ρ*dist u.1 v.1+ε*dist u v ∧
      dist (D.drift a u) (D.drift a v) ≤ ε*dist u v) :
    Local D := by
  refine ⟨hR,hd,hm,hr,hl,hcR,hcD,inverse_continuous_on_slab c,?_,?_⟩
  · intro a u v hu hv M h
    exact history_base_weights hw he hq hS (hL a u v hu hv).1 (hL a u v hu hv).2 h
  · intro a u v hu hv M hr' hs' hx'
    exact history_inverse_weights c hW a hu hv hr' hs' hx'

#print axioms history_local_of_estimates


end MAIS.CoinLine.ParityChart
