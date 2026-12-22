module

public import StructureCompetition.MomentComparison.Orientation

/-! Exact equality in the nuclear distance problem is equivalent to a balanced contact mixture. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Cone

variable {K : Cone E} {p : E} {Z : Sym E}

theorem mixed_of_optimal (hp : ‖p‖ = 1) (hw : K.miss p = K.error)
    (hz : Z ∈ K.moments) (hs : K.error^2 < 1/2) (he : nuclear (Z-atom p) = K.ratio) :
    K.Mixed p Z := by
  obtain ⟨_,ht,hq,hfix⟩ := K.optimal_structure hp hw hz hs he
  obtain ⟨n,u,_,hu,heq⟩ := K.finite_moments hz
  have hzero (i : Fin n) : quad (K.candidate p) (u i) = 0 := by
    have hpos := (K.candidate_dual hp hw).2.1
    rw [← heq,map_sum] at hq
    simp only [observe_atom] at hq
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos _ (hu j))).mp hq i (Finset.mem_univ _)
  choose v hv ha using fun i => K.orient_zero hp hw (hu i) (hzero i)
  exact K.mixed_of_data (fun i => ‖u i‖^2) hv (fun _ => sq_nonneg _) ht hfix
    ((Finset.sum_congr rfl fun i _ => (ha i).symm).trans heq)

theorem Mixed.optimal (h : K.Mixed p Z) (hp : ‖p‖ = 1) :
    Z ∈ K.moments ∧ PSD (Z-atom p) ∧ tr Z = 1+K.ratio ∧ nuclear (Z-atom p) = K.ratio := by
  obtain ⟨n,v,w,hv,hw,hs,hm,he⟩ := h
  have hn : K.inrad⁻¹ ≠ 0 := inv_ne_zero K.inrad_pos.ne'
  have hh := second_known hw hs (fun i => (hv i).1) hn
    (p := p) (by rwa [inv_inv])
  have hy : second w (fun i => K.inrad⁻¹ • v i) = Z := by
    have hh' : second w (fun i => K.inrad⁻¹ • v i) = (K.inrad⁻¹)^2 • second w v := by
      rw [second,second,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [atom_scale,smul_comm]
    rw [hh',he,inv_pow,inv_smul_smul₀ (pow_ne_zero 2 K.inrad_pos.ne')]
  dsimp only at hh
  rw [hy,K.inverse_radius] at hh
  refine ⟨hh.1,hh.2.1,hh.2.2,?_⟩
  rw [hh.2.1.nuclear_eq,map_sub,tr_atom,hp,hh.2.2]
  ring

theorem optimal_iff (hp : ‖p‖ = 1) (hw : K.miss p = K.error) (hs : K.error^2 < 1/2) :
    (Z ∈ K.moments ∧ nuclear (Z-atom p) = K.ratio) ↔ K.Mixed p Z :=
  ⟨fun h => mixed_of_optimal hp hw h.1 hs h.2,
   fun h => ⟨(h.optimal hp).1,(h.optimal hp).2.2.2⟩⟩

theorem exists_mixed [Nontrivial E] (hp : ‖p‖ = 1) (hw : K.miss p = K.error)
    (hs : K.error^2 < 1/2) : ∃ Z, K.Mixed p Z := by
  obtain ⟨Z,hz,hd,he⟩ := (K.best_noise hp).1
  refine ⟨Z,mixed_of_optimal hp hw hz hs ?_⟩
  rw [hd.nuclear_eq,map_sub,tr_atom,hp,he,K.gauge_worst hp hw,K.inverse_radius]
  ring

end Cone

end

end StructureCompetition.MomentComparison
