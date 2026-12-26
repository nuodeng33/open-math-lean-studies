import RankCompetition.TR05.Order
import RankCompetition.TR05.Regular
import RankCompetition.TR05.PivotGood

/-!
From a single mixed-join differential to the original (unnormalized)
ordinary mean. Exceptional parameters are removed by a null-set argument.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
open NLA.TR06 (pairedL2Map)
variable {p : Entry n} {a b : Fin r}

theorem integral_top (hd : 0 < d) (hn : ∀ j, 0 < n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hab : a ≠ b)
    {x : Space p r} (ht : x (time p a) = 0)
    (hl : Tagged a b x) (hA : Transverse a b x) :
    ordinaryIntegral n r = ⊤ := by
  obtain ⟨W,hW,hae,hsm⟩ := good_output_set hd hn hr hg (anchors p r)
  obtain ⟨V,hV,hne,hsep⟩ := label_separation ht hl
  let F := total (p:=p) a b
  let T := fun y : Space p r => y (time p a)
  have hc : Continuous T := PiLp.continuous_apply 2 _ _
  have hf : ContDiff ℝ 1 F := smooth_total a b
  obtain ⟨U,hsub,hu,hx⟩ := mem_nhds_iff.mp (inter_mem hV (injective_near hf hA))
  let S := U ∩ {y | 0 < T y} ∩ F ⁻¹' W
  have hopen : IsOpen S :=
    (hu.inter (isOpen_lt continuous_const hc)).inter (hW.preimage hf.continuous)
  have hfull : ∀ᵐ y ∂volume, y ∈ U → 0 < y (time p a) → y ∈ S := by
    filter_upwards [ae_twist hab hae] with y hy
    intro hym hpos
    refine ⟨⟨hym,hpos⟩,?_⟩
    change total a b y ∈ W
    rw [total_eq hab hpos.ne']
    exact hy hpos.ne'
  have hv (y) (hy : y ∈ S) : y ∈ V := (hsub hy.1.1).1
  have hp (y) (hy : y ∈ S) : 0 < y (time p a) := hy.1.2
  have hadd (y) (hy : y ∈ S) : Decomposition (F y) (fun k => term a b k y) :=
    term_decomposition hd hab (hp y hy).ne' (hne y (hv y hy) (hp y hy))
  have hs (y) (hy : y ∈ S) : SmoothIdentifiable n r (F y) :=
    hsm _ hy.2 ⟨_,hadd y hy⟩
  have hdet (y) (hy : y ∈ S) :
      Detects (F y) r (fderiv ℝ F y) (axis (time p a)) (y (time p a)) :=
    detectable hd hab (hp y hy).ne' (hne y (hv y hy) (hp y hy))
  have hi (y) (hy : y ∈ S) : Function.Injective (fderiv ℝ F y) :=
    immersed (hs y hy) (hsub hy.1.1).2 (hdet y hy)
  have hinj : InjOn F S := by
    intro y hy z hz he
    have hdec : Decomposition (F y) (fun k => term a b k z) := he.symm ▸ hadd z hz
    obtain ⟨σ,hσ⟩ := (hs y hy).2.1 _ _ (hadd y hy) hdec
    apply recover hab (hp y hy).ne' (hp z hz).ne'
      (hne y (hv y hy) (hp y hy)) (hne z (hv z hz) (hp z hz))
    intro k
    have hk : k=σ k := hsep y (hv y hy) z (hv z hz) (hp y hy) (hp z hz) k (σ k) (hσ k)
    exact (hσ k).trans (congrArg (fun l => term a b l z) hk.symm)
  exact collision_integral n r F _ x (dimension_statement d n r (anchors p r)).2.1
    hf ht hA (hu.mem_nhds hx) hopen.measurableSet hfull hs hi hinj hdet

end Pair
end RankCompetition.TR05
