import ParityHistPiece
import ParityHistDataJoint
/-! Appendix B's relaxed alphabet is exactly the realizable open masks.
For the *upper count* it suffices to keep only the weak positive cut;
no illegitimate simplification of the actual survival event results. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical
variable {η s t d : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
  {D : Dynamics (OpenMasks b)} {k : ℕ}


def relaxed (b : OrthonormalBasis (Fin 3) ℝ E3) (m : OpenMasks b) (z : History.Row) : Prop :=
  ∀ i : Site, H i = 0 →
    (i ∈ pattern (openChoice m) → 0 ≤ g (planeH b z.2.2) i) ∧
    (i ∉ pattern (openChoice m) → g (planeH b z.2.2) i ≤ 0)

theorem relaxed_closed (b : OrthonormalBasis (Fin 3) ℝ E3) (m : OpenMasks b) :
    IsClosed {u : History.Row | relaxed b m u} := by
  unfold relaxed
  simp only [Set.setOf_forall,Set.setOf_and]
  refine isClosed_iInter fun i => isClosed_iInter fun _ =>
    IsClosed.inter (isClosed_iInter fun _ => ?_) (isClosed_iInter fun _ => ?_)
  · exact isClosed_le continuous_const ((plane_gate_cont b i).comp continuous_snd.snd)
  · exact isClosed_le ((plane_gate_cont b i).comp continuous_snd.snd) continuous_const

theorem relaxed_weak (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : OpenMasks b) (z : History.Row)
    (h : physicalGuards η b openChoice m z) : relaxed b m z :=
  fun i hi => ⟨fun hp => ((h.1 i hi).mp hp).le,
    fun hp => le_of_not_gt (fun u => hp ((h.1 i hi).mpr u))⟩

theorem point_axis_det {w : Fin k → OpenMasks b}
    (L : Local D) {x : Plane} {z : ListOf k} (ht : Trail D (relaxed b) (slab D) w z)
    (hz : z 0 = (0,s,x)) (i : Fin (k+1)) :
    (z i).1 = 0 ∧ (z i).2.1 = s := by
  induction i using Fin.induction with
  | zero => simp [hz]
  | succ i ih =>
    have hr := L.rad_maps (w i) _ (ht.1 i.castSucc)
    have hd := L.drift_size (w i) _ (ht.1 i.castSucc)
    rw [(ht.2 i).2,History.image]
    simp only [ih.1,zero_mul,zero_pow (by decide : (2:ℕ)≠0),mul_zero,
      abs_nonpos_iff,Set.Icc_self,Set.mem_singleton_iff] at hr hd
    simp only [hr,hd,ih.2,add_zero,true_and]

def PointwiseQuestion : Prop :=
  ∀ (b : OrthonormalBasis (Fin 3) ℝ E3), b 0 = unitAxis →
    ∀ X m ρ : ℝ, 0 < m → m < sLo → transverseBound ≤ X → 0 ≤ ρ → ρ < 1 →
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → ∀ B : PhysicalC3Data η b X m ρ,
      ∀ s ∈ Icc sLo sHi,
        AxisData B.D B.cone (physicalGuards η b openChoice) (relaxed b) s

theorem geometric_of_pointwise (h : PointwiseQuestion) : LocalGeometricQuestion := by
  intro b hb X m ρ hm hm' hX hρ hρ'
  filter_upwards [h b hb X m ρ hm hm' hX hρ hρ'] with η hh he B
  have hc : IsCompact (slab B.D) := by
    rw [slab,B.hSpan]
    exact isCompact_Icc.prod (isCompact_Icc.prod B.D.compact)
  exact C4 B.good B.cone hc (relaxed_closed b) (fun a z _ => relaxed_weak η b a z) (hh he B)

theorem paper_of_pointwise_and_single (h : PointwiseQuestion)
    (hr : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → NoSingle η) : PaperStatement :=
  paper_of_geometric_and_single (geometric_of_pointwise h) hr

#print axioms point_axis_det
#print axioms paper_of_pointwise_and_single

end MAIS.CoinLine.ParityChart
