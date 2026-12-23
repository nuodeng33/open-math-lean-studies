module

public import StructureCompetition.BinaryForms.Landing

/-! The whole interior of each full arc is lifted by a single rotated branch. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d : ℕ} {P : ℝ[X]} {x y a : ℝ} {A : ℕ → ℂ} {B : ℂ → ℂ} {φ : ℝ → ℝ}

theorem ArcMatch.branch (h : ArcMatch d P x y a φ) (ha : FourierData d P A)
    (hb : ClosedRatio d (diskPolynomial d A) B) :
    ∃ ζ : ℂ, ζ^d=1 ∧ ∀ t∈Ioo x y, turnedRatio B ζ (cis (φ t))=angularRatio φ t := by
  obtain ⟨s,hs⟩ := Set.nonempty_Ioo.mpr h.arc.lt
  obtain ⟨ζ,hζ,he⟩ := h.land ha hb hs
  have hc : Continuous (fun t => cis (φ t)) := continuous_cis.comp h.cont
  have ht := hb.turn hζ
  have hv : ContinuousOn (fun t => turnedRatio B ζ (cis (φ t))) (Ioo x y) :=
    ht.closed.comp hc.continuousOn (fun _ _ => mem_closed_disk.mpr (circle_norm _).le)
  have hr (t) (_ : t∈Ioo x y) := ht.boundary_root (circle_norm (φ t))
  have hu := hb.data.agreement isPreconnected_Ioo hc.continuousOn
    (continuous_angular h.cont).continuousOn hv (fun _ hz => h.regular ha hz)
    (fun _ hz => h.equation ha hz) hr hs he.symm
  exact ⟨ζ,hζ,fun _ ht => (hu ht).symm⟩

structure LiftedArc (d : ℕ) (B : ℂ → ℂ) (x y a : ℝ) (φ : ℝ → ℝ) : Prop
    extends Parametrizes x y a (step d) φ where
  values : ∀ t∈Ioo x y, inverseTrace B (cis (φ t))=cis t

theorem FullArc.lift (h : FullArc d P x y) (ha : FourierData d P A)
    (hb : ClosedRatio d (diskPolynomial d A) B) :
    ∃ a φ, LiftedArc d B x y a φ := by
  obtain ⟨a,φ,hφ⟩ := h.matching hb.data.positive
  obtain ⟨ζ,hζ,he⟩ := hφ.branch ha hb
  refine ⟨ζ.arg+a,fun t => ζ.arg+φ t,⟨continuous_const.add hφ.cont,
    by rw [hφ.left],by rw [hφ.right,add_assoc],fun t ht => ?_⟩,fun t ht => ?_⟩
  · obtain ⟨c,hc,hc'⟩ := hφ.deriv _ ht
    exact ⟨c,hc,hc'.const_add _⟩
  rw [cis_add,unit_cis (norm_root_unity hb.data.positive hζ),inverseTrace,
    mul_comm ζ (cis _),mul_assoc]
  have hv := he _ ht
  rw [turnedRatio,mul_comm ζ (cis _)] at hv
  rw [hv,cis_ratio]

theorem Parametrizes.monotone {k : ℝ} (h : Parametrizes x y a k φ) :
    StrictMonoOn φ (Icc x y) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont.continuousOn
  rw [interior_Icc]
  intro t ht
  obtain ⟨c,hc,hc'⟩ := h.deriv t ht
  rwa [hc'.deriv]

theorem Parametrizes.onto {k : ℝ} (h : Parametrizes x y a k φ) (hl : x<y) :
    Ioo a (a+k)⊆φ '' Ioo x y := by
  have he := intermediate_value_Ioo hl.le h.cont.continuousOn
  rwa [h.left,h.right] at he

end
end StructureCompetition.BinaryForms
