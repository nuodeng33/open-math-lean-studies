module

public import StructureCompetition.SignedGluing.TableRules

/-!
# A compact neighborhood with every inversion guard

SIGNED-GLUING.md §2. The same neighborhood handles arbitrary
approximating programs. In particular the third logarithmic entry is
checked before a prefix is reconstructed.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {x : TrialSpace} {p : TrialSpace → ℝ[X]}

theorem trial_log (h : TrialRows x p) (k : ℕ) :
    ContinuousAt (fun y => logDrops k (p y)) x := by
  simp only [logDrops,logRows,head_coeff]
  have f (i : ℕ) := (h (revAt k i)).smooth.continuousAt
  exact (f 2).prodMk ((f 3).prodMk ((f 5).sub ((f 2).mul (f 3))))

theorem window.near (h : window x) : ∀ᶠ y in 𝓝 x, window y := by
  have hf := (trial_upper x 24).smooth.continuousAt.eventually_ne h.1
  have hg := (trial_lower x 8).smooth.continuousAt.eventually_ne h.2.1
  have ht := (trial_log h.top_rule 24).sub ((trial_log h.low_rule 8).const_smul (3:ℝ))
  have ht' := ht.eventually_ne (sub_ne_zero.mpr h.2.2.1)
  have hr := h.rules.res.smooth.continuousAt.eventually_ne h.2.2.2
  filter_upwards [hf,hg,ht',hr] with y hy hz hn hh
  exact ⟨hy,hz,sub_ne_zero.mp hn,hh⟩

theorem window_open : IsOpen {x | window x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => window.near hx

theorem window_enlarge {S : Set TrialSpace} (hs : IsCompact S) (hw : ∀ x ∈ S, window x) :
    ∃ (A : Set TrialSpace) (δ : ℝ), IsCompact A ∧ 0 < δ ∧
      (∀ x ∈ A, window x) ∧ S ⊆ A ∧ ∀ x ∈ S, ∀ y, dist x y < δ → y ∈ A := by
  obtain ⟨δ,hδ,h⟩ := hs.exists_cthickening_subset_open window_open (fun _ hx => hw _ hx)
  refine ⟨_,δ,hs.cthickening,hδ,fun _ hx => h hx,Metric.self_subset_cthickening _,?_⟩
  intro x hx y hy
  apply Metric.thickening_subset_cthickening
  exact Metric.mem_thickening_iff.mpr ⟨x,hx,by rwa [dist_comm]⟩

end
end StructureCompetition.SignedGluing
