import AffinePrefixCommonRoot
import AffinePrefixCubicRoot
namespace StructureCompetition.PrefixFamilies
open Filter Set Topology
noncomputable section
theorem cub20_strict (B C D : ℝ) (h : B^2/40 < C) :
    StrictMono (cub 20 B C D) := by
  intro x y hxy
  have eq : cub 20 B C D y-cub 20 B C D x =
      (y-x)*(20*(y^2+y*x+x^2)+B*(y+x)+C) := by unfold cub;ring
  have hp : 0<20*(y^2+y*x+x^2)+B*(y+x)+C := by
    nlinarith [sq_nonneg (x+y+B/20),sq_nonneg x,sq_nonneg y]
  linarith [mul_pos (sub_pos.mpr hxy) hp]
theorem cubic_root_cont {T : Type*} [TopologicalSpace T] (B C D : T→ℝ)
    (cb : Continuous B) (cc : Continuous C) (cd : Continuous D)
    (h : ∀ p, B p^2/40<C p) :
    ∃ r : T→ℝ,Continuous r ∧ ∀ p,cub 20 (B p) (C p) (D p) (r p)=0 := by
  choose r hr using fun p=>real_cubic20 (B p) (C p) (D p)
  change ∀ p, cub 20 (B p) (C p) (D p) (r p)=0 at hr
  have mono (p:T) := cub20_strict (B p) (C p) (D p) (h p)
  refine ⟨r,continuous_iff_continuousAt.mpr (fun p=>?_ ),hr⟩
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have clo : Continuous (fun z=>cub 20 (B z) (C z) (D z) (r p-ε)) := by unfold cub;fun_prop
  have chi : Continuous (fun z=>cub 20 (B z) (C z) (D z) (r p+ε)) := by unfold cub;fun_prop
  have hlo : cub 20 (B p) (C p) (D p) (r p-ε)<0 := by
    rw [←hr p];exact mono p (by linarith)
  have hhi : 0<cub 20 (B p) (C p) (D p) (r p+ε) := by
    rw [←hr p];exact mono p (by linarith)
  filter_upwards [clo.continuousAt.eventually (gt_mem_nhds hlo),
    chi.continuousAt.eventually (lt_mem_nhds hhi)] with x hlx hhx
  have a : r p-ε<r x := by
    apply (mono x).lt_iff_lt.mp
    rw [hr x]
    exact hlx
  have b : r x<r p+ε := by
    apply (mono x).lt_iff_lt.mp
    rw [hr x]
    exact hhx
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩
#print axioms cubic_root_cont
end
end StructureCompetition.PrefixFamilies
