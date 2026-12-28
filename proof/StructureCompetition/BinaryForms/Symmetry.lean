module

public import StructureCompetition.BinaryForms.Mirror

/-! Uniqueness in any chart and full reflection symmetry at every supported line. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {b s : ℝ} {S T : Finset ℝ} {w v : ℝ → ℝ}

theorem chart_back (hl : ∀ t∈S, t∈Ioc b (b+π)) (x : ℝ) :
    (S.image (chart x)).image (chart b)=S := by
  ext t
  constructor
  · intro ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rwa [chart_chart,chart_self (hl _ hz)]
  intro ht
  exact Finset.mem_image.mpr ⟨chart x t,Finset.mem_image_of_mem _ ht,
    by rw [chart_chart,chart_self (hl _ ht)]⟩

theorem Lift.unique (h : Lift d P b S w) (k : Lift d P b T v) (hn : Nonconstant d P) :
    S=T ∧ ∀ t∈S, w t=v t := by
  obtain ⟨he,hw⟩ := (h.shift (-(π/2))).support.unique (k.shift (-(π/2))).support hn
  refine ⟨(chart_back h.loc (-(π/2))).symm.trans
    ((congrArg (Finset.image (chart b)) he).trans (chart_back k.loc _)),fun t ht => ?_⟩
  have hv := hw (chart (-(π/2)) t) (Finset.mem_image_of_mem _ ht)
  rwa [chart_chart,chart_self (h.loc _ ht)] at hv

theorem Lift.mirror_eq (h : Lift d P b S w) (hc : 3≤S.card) (ht : b+π∈S) :
    P=mirrored d P b S w := by
  apply h.rigid (h.mirror ht) hc ht (Finset.mem_image.mpr ⟨_,ht,reflect_top _⟩)
  · rw [h.mirror_value,show 2*(b+π)-(b+π)=b+π by ring]
  rw [Function.comp_apply,reflect_top]

theorem Lift.symmetric (h : Lift d P b S w) (hc : 3≤S.card) (hs : s∈S) (t : ℝ) :
    traceForm d P (2*s-t)=traceForm d P t := by
  have g := h.shift s
  have gc : 3≤(S.image (chart s)).card := by
    rw [Finset.card_image_of_injOn (chart_inj h.loc _)]; exact hc
  have hv := g.mirror_value t
  rw [←g.mirror_eq gc (chart_top hs),show 2*(s+π)-t=2*s-t+π+π by ring,
    antipodal,antipodal,←mul_assoc,←sq,←pow_mul,Nat.mul_comm,pow_mul,neg_sq,
    one_pow,one_pow,one_mul] at hv
  exact hv.symm

theorem Lift.reflects (h : Lift d P b S w) (hc : 3≤S.card)
    (hn : Nonconstant d P) (ht : b+π∈S) :
    S=S.image (reflectSite b) ∧ ∀ t∈S, w t=w (reflectSite b t) := by
  have k := h.mirror ht
  rw [←h.mirror_eq hc ht] at k
  exact h.unique k hn

end
end StructureCompetition.BinaryForms
