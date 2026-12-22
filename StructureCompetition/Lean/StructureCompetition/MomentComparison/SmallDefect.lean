module

public import StructureCompetition.MomentComparison.TraceMap

/-! The example is semialgebraic and arbitrarily small unweighted defects do not suffice. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

namespace DefectExample

lemma tiny_graph : Semi (fun z : (Map × ℝ) × Plane => z.1.1 = tiny z.1.2 z.2) := by
  let U := ((Map × ℝ) × Plane) × Sym ℝ
  have hΦ : PMap (fun u : U => u.1.1.1) := PMap.fst.comp (PMap.fst.comp PMap.fst)
  have ht : IsPoly (fun u : U => u.1.1.2) := (PMap.snd.comp (PMap.fst.comp PMap.fst)).scalar
  have hp : PMap (fun u : U => u.1.2) := PMap.snd.comp PMap.fst
  have hz : PMap (fun u : U => u.2) := PMap.snd
  have h := semi_sym_eq (hΦ.eval hz) (PMap.smul (hz tr) (PMap.smul ht (poly_atom.comp hp)))
  refine h.forall_vector.congr ?_
  intro z
  exact ⟨fun hh => LinearMap.ext hh,fun he Z => DFunLike.congr_fun he Z⟩

theorem family_semi : Semi (fun z => z ∈ family) := by
  have h : Semi (fun z : (Map × ℝ) × Plane => ‖z.2‖ = 1 ∧ z.1.1 = tiny z.1.2 z.2) :=
    (semi_unit PMap.snd).and tiny_graph
  exact PMap.snd.scalar.positive.and h.exists_vector

lemma point_generation {p : Plane} (hp : ‖p‖ = 1) {t : ℝ} (ht : 0 < t) :
    (tiny t p,t) ∈ family ∧ mass (tiny t p) = t ∧
    t⁻¹ • tiny t p (atom 1) = atom p ∧ t⁻¹ * t = 1 := by
  exact ⟨⟨ht,p,hp,rfl⟩,tiny_mass hp ht,by rw [tiny_unit,inv_smul_smul₀ ht.ne'],inv_mul_cancel₀ ht.ne'⟩

theorem small_unweighted {p : Plane} (hp : ‖p‖ = 1)
    {ε M : ℝ} (he : 0 < ε) (hm : 0 < M) :
    ∃ (Φ : Map) (b w : ℝ), (Φ,b) ∈ family ∧ 0 < b ∧ b < ε ∧ mass Φ = b ∧
      M < w ∧ w • Φ (atom 1) = atom p ∧ w*b = 1 := by
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min he (inv_pos.mpr hm))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := point_generation hp ht
  exact ⟨_,_,_,h₁,ht,(lt_min_iff.mp hu).1,h₂,
    (lt_inv_comm₀ hm ht).mpr (lt_min_iff.mp hu).2,h₃,h₄⟩

lemma trace_price {Y : Triple Plane} (hy : Y ∈ dataCone family) : tr Y.1 = Y.2.1 := by
  obtain ⟨_,_,Φ,b,w,x,ha,_,hx,hv,hd,_⟩ := reduce_triple hy
  rw [← hv,← hd,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨_,p,hp,hΦ⟩ := ha i
  change Φ i = tiny (b i) p at hΦ
  rw [hΦ,tiny_apply,map_smul,map_smul,map_smul,tr_atom,tr_atom,hp,hx]
  simp

theorem weighted_lower {Y : Triple Plane} (hy : Y ∈ dataCone family)
    {p : Plane} (hp : ‖p‖ = 1) : 1 ≤ nuclear (atom p-Y.1) + Y.2.1 := by
  have h := (le_abs_self _).trans (observe_unit (Q := (1 : Op Plane)) (by simp) (atom p-Y.1))
  rw [observe_id,map_sub,tr_atom,hp,one_pow,trace_price hy] at h
  exact sub_le_iff_le_add.mp h

theorem weighted_fails : ¬ Approximates family (sphere 0 1) := by
  intro h
  obtain ⟨p,hp,_⟩ := axes.worst
  obtain ⟨_,Y,hy,he,_⟩ := approximates_iff.mp h p (by rwa [mem_sphere,dist_zero_right]) 1 one_pos
  exact (weighted_lower hy hp).not_gt he

end DefectExample

end

end StructureCompetition.MomentComparison
