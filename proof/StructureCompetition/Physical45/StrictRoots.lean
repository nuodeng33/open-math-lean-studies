module

public import StructureCompetition.Physical45.AllVolumes

/-! Compact boxes force every nearby root to lie in one compact set of strictly legal charts. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

open Transition45

variable {a η L : ℝ} {m : ℕ} {w : Cubic} {z : Fin m → Marks45.Chart}

theorem confined (h : OriginalList a w z) (y : Center) (hη : 0 < η) (L : ℝ) :
    ∃ K : Set Marks45.Chart, IsCompact K ∧ (∀ x ∈ K, Strict x) ∧
      ∀ᶠ d in 𝓝 ((0:ℝ),nil w), ∀ x ∈ box a η L,
        y.physicalMap chart (d.1,x) = d.2 → chart x ∈ K := by
  obtain ⟨K,hK,incl,sub⟩ := exists_compact_between (finite_range z).isCompact strict_open
    (by rintro _ ⟨i,rfl⟩;exact h.legal i)
  refine ⟨K,hK,fun _ hx => sub hx,?_⟩
  have cont : Continuous (fun d : (ℝ × Active) × Normal =>
      y.physicalMap chart (d.1.1,d.2)-d.1.2) :=
    (y.path_smooth.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).sub continuous_fst.snd
  have near : ∀ᶠ d in 𝓝 ((0:ℝ),nil w), ∀ x ∈ box a η L,
      y.physicalMap chart (d.1,x)-d.2 = 0 → chart x ∈ K := by
    refine compact_fiber (f := fun d : (ℝ × Active) × Normal =>
      y.physicalMap chart (d.1.1,d.2)-d.1.2) (R := fun _ x => chart x ∈ K)
      (compact_box a η L) (fun _ _ => cont.continuousAt) ?_
    intro x hx he
    have hp := hη.trans_le hx.2.1.1
    obtain ⟨i,hi⟩ := (h.seed y).complete x hx.1 hp (sub_eq_zero.mp he)
    have he' : z i = chart x := by
      rw [← hi,Function.comp_apply,chart_unchart (h.legal i).distinct]
    have hm : chart x ∈ interior K := incl ⟨i,he'⟩
    have hs : Continuous (fun d : (ℝ × Active) × Normal => chart d.2) :=
      chart_smooth.continuous.comp continuous_snd
    exact (hs.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hm)).mono
      fun _ ok _ => ok
  exact near.mono fun _ hd x hx he => hd x hx (sub_eq_zero.mpr he)

end
end StructureCompetition.Physical45.Weights
